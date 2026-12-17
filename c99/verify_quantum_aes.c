/*
 * Independent Decoupled Zero-Float Verifier #2 (Strict C99, zero floats, zero external deps).
 * DECOUPLED INPUT FORMAT: Parses OpenQASM 2.0 files in qasm/ DIRECTLY (zero reads from data/ JSON!).
 * Compile: gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_quantum_aes c99/verify_quantum_aes.c
 *
 * Independently verifies all 19 flagship quantum S-box circuits from qasm/ (OpenQASM 2.0):
 *   - Algebraic FIPS-197 AES S-box from scratch over GF(2^8) = F_2[x]/(x^8+x^4+x^3+x+1) + 0x63
 *   - Algebraic Dillon (2010) 6-bit APN permutation from scratch via GF(2^3) Open Butterfly (zero lookup table!)
 *   - Exact 256-way (4 x uint64_t) bit-sliced simulation for all 19 OpenQASM 2.0 circuits
 *   - Arbitrary-b verification for every C2_out_of_place_xor circuit
 *   - Strict |0>-target precondition before every gidney_and & postcondition after every gidney_and_dg
 *   - Exact physical Clifford+T width W_CT, T-count, T-depth, Toffoli-depth, Full-depth, gate counts
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_WIDTH 128
#define MAX_GATES 4096
#define MAX_LAYERS 64

typedef enum {
    OP_X = 0,
    OP_CNOT = 1,
    OP_TOFFOLI = 2,
    OP_AND = 3,
    OP_AND_DG = 4
} GateOp;

typedef struct {
    GateOp op;
    int a, b, c;
} Gate;

typedef struct {
    uint64_t w[4];
} Bits256;

static const char *QASM_FILES[19] = {
    "qasm/aes_gidney_td3_42and_c1.qasm",
    "qasm/aes_gidney_td3_42and_c2.qasm",
    "qasm/aes_gidney_td4_33and_c1.qasm",
    "qasm/aes_gidney_td4_33and_c2.qasm",
    "qasm/aes_gidney_td4_b121_42and_c1.qasm",
    "qasm/aes_gidney_td4_b121_42and_c2.qasm",
    "qasm/aes_gidney_td5_32and_c1.qasm",
    "qasm/aes_gidney_td6_33and_c1.qasm",
    "qasm/aes_gidney_td6_33and_c2.qasm",
    "qasm/aes_gidney_td7_32and_c1.qasm",
    "qasm/aes_nct_td6_42and_c1.qasm",
    "qasm/aes_nct_w20_c1.qasm",
    "qasm/aes_nct_w20_c2.qasm",
    "qasm/aes_nct_w21_c1.qasm",
    "qasm/aes_nct_w25_46toff_c1.qasm",
    "qasm/aes_nct_w26_48toff_c1.qasm",
    "qasm/aes_nct_w30_48toff_par_c1.qasm",
    "qasm/dillon_2010_gidney_td3_11and_c1.qasm",
    "qasm/dillon_2010_gidney_td3_11and_c2.qasm"
};

static uint8_t AES_SBOX[256];
static uint8_t DILLON_2010[64];

static uint8_t gf256_mul(uint8_t a, uint8_t b) {
    uint8_t r = 0;
    for (int i = 0; i < 8; i++) {
        if (b & 1U) r ^= a;
        uint8_t hi = (uint8_t)(a & 0x80U);
        a = (uint8_t)(a << 1);
        if (hi) a ^= 0x1BU;
        b >>= 1;
    }
    return r;
}

static uint8_t gf256_inv(uint8_t a) {
    if (a == 0) return 0;
    uint8_t r = 1, base = a;
    int e = 254;
    while (e > 0) {
        if (e & 1) r = gf256_mul(r, base);
        base = gf256_mul(base, base);
        e >>= 1;
    }
    if (gf256_mul(a, r) != 1) {
        fprintf(stderr, "FATAL: GF(256) inverse check failed for %u\n", (unsigned)a);
        exit(1);
    }
    return r;
}

static uint8_t gf8_mul(uint8_t a, uint8_t b) {
    uint8_t r = 0;
    for (int i = 0; i < 3; i++) {
        if (b & 1U) r ^= a;
        uint8_t hi = (uint8_t)(a & 4U);
        a = (uint8_t)((a << 1) & 7U);
        if (hi) a ^= 3U; /* t^3 + t + 1 */
        b >>= 1;
    }
    return r;
}

static uint8_t gf8_pow(uint8_t a, int e) {
    uint8_t r = 1;
    for (int i = 0; i < e; i++) r = gf8_mul(r, a);
    return r;
}

static uint8_t apply_mat6(const uint8_t cols[6], uint8_t x) {
    uint8_t r = 0;
    for (int i = 0; i < 6; i++) {
        if ((x >> i) & 1U) r ^= cols[i];
    }
    return r;
}

static void init_standards(void) {
    /* 1. Derive FIPS-197 AES S-box algebraically in GF(2^8) */
    for (int x = 0; x < 256; x++) {
        uint8_t inv = gf256_inv((uint8_t)x);
        uint8_t y = 0;
        for (int i = 0; i < 8; i++) {
            uint8_t bit = (uint8_t)(
                ((inv >> i) ^
                 (inv >> ((i + 4) % 8)) ^
                 (inv >> ((i + 5) % 8)) ^
                 (inv >> ((i + 6) % 8)) ^
                 (inv >> ((i + 7) % 8))) & 1U);
            y |= (uint8_t)(bit << i);
        }
        AES_SBOX[x] = (uint8_t)(y ^ 0x63U);
    }
    if (AES_SBOX[0] != 0x63 || AES_SBOX[1] != 0x7c || AES_SBOX[255] != 0x16) {
        fprintf(stderr, "FATAL: AES S-box algebraic check failed\n");
        exit(1);
    }

    /* 2. Derive Dillon (2010) 6-bit APN permutation algebraically via GF(2^3) Open Butterfly */
    const uint8_t l_in[6]  = {34, 8, 60, 6, 4, 5};
    const uint8_t l_out[6] = {53, 14, 45, 43, 1, 33};
    for (int z = 0; z < 64; z++) {
        uint8_t xy = (uint8_t)(apply_mat6(l_in, (uint8_t)z) ^ 9U);
        uint8_t x = (uint8_t)(xy & 7U);
        uint8_t y = (uint8_t)((xy >> 3) & 7U);
        uint8_t u = (uint8_t)(gf8_pow((uint8_t)(x ^ gf8_pow(y, 3)), 5) ^ gf8_mul(2U, y));
        uint8_t v = (uint8_t)(gf8_pow((uint8_t)(y ^ gf8_mul(2U, u)), 3) ^ gf8_pow(u, 3));
        DILLON_2010[z] = apply_mat6(l_out, (uint8_t)((u | (v << 3)) ^ 42U));
    }
    if (DILLON_2010[0] != 0 || DILLON_2010[1] != 54 || DILLON_2010[63] != 22) {
        fprintf(stderr, "FATAL: Dillon 2010 algebraic Open Butterfly check failed\n");
        exit(1);
    }
    int seen[64] = {0};
    for (int x = 0; x < 64; x++) seen[DILLON_2010[x]]++;
    for (int x = 0; x < 64; x++) {
        if (seen[x] != 1) {
            fprintf(stderr, "FATAL: Dillon 2010 not bijective\n");
            exit(1);
        }
    }
    for (int dx = 1; dx < 64; dx++) {
        int cnt[64] = {0};
        for (int x = 0; x < 64; x++) {
            int dy = DILLON_2010[x] ^ DILLON_2010[x ^ dx];
            cnt[dy]++;
            if (cnt[dy] > 2) {
                fprintf(stderr, "FATAL: Dillon 2010 not APN\n");
                exit(1);
            }
        }
    }
}

static int b256_is_zero(Bits256 a) {
    return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0ULL;
}

static Bits256 b256_xor(Bits256 a, Bits256 b) {
    Bits256 r;
    for (int i = 0; i < 4; i++) r.w[i] = a.w[i] ^ b.w[i];
    return r;
}

static Bits256 b256_and(Bits256 a, Bits256 b) {
    Bits256 r;
    for (int i = 0; i < 4; i++) r.w[i] = a.w[i] & b.w[i];
    return r;
}

static int b256_get(Bits256 a, int idx) {
    return (int)((a.w[idx >> 6] >> (idx & 63)) & 1ULL);
}

static void b256_set(Bits256 *a, int idx) {
    a->w[idx >> 6] |= (1ULL << (idx & 63));
}

static int max2(int a, int b) { return a > b ? a : b; }
static int max3(int a, int b, int c) { return max2(a, max2(b, c)); }

typedef struct {
    int n_bits;
    int width;
    int is_gidney;
    int is_c2;
    int in_wires[8];
    int out_wires[8];
    int n_gates;
    int c_x, c_cnot, c_toff, c_and, c_and_dg;
    int c_td, c_fd, c_g_td, c_g_par, c_w_ct, c_t;
} QasmMeta;

static void parse_csv_ints(const char *s, int *out, int expected_n) {
    int count = 0;
    const char *p = s;
    while (*p && count < expected_n) {
        while (*p == ' ' || *p == ',' || *p == '\t') p++;
        if (!*p || *p == '\n' || *p == '\r') break;
        char *end = NULL;
        out[count++] = (int)strtol(p, &end, 10);
        if (end == p) exit(1);
        p = end;
    }
    if (count != expected_n) {
        fprintf(stderr, "FATAL: expected %d wire indices, parsed %d\n", expected_n, count);
        exit(1);
    }
}

static void parse_qasm_file(const char *path, QasmMeta *meta, Gate *gates) {
    FILE *f = fopen(path, "r");
    if (!f) {
        fprintf(stderr, "FATAL: cannot open %s\n", path);
        exit(1);
    }
    memset(meta, 0, sizeof(*meta));
    int saw_openqasm = 0, saw_qreg = 0;
    char line[512];
    while (fgets(line, sizeof(line), f)) {
        char *p = line;
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '\0' || *p == '\n' || *p == '\r') continue;

        if (strncmp(p, "OPENQASM 2.0;", 13) == 0) {
            saw_openqasm = 1;
        } else if (strncmp(p, "include ", 8) == 0 || strncmp(p, "gate ", 5) == 0) {
            continue;
        } else if (strncmp(p, "// n_bits:", 10) == 0) {
            meta->n_bits = (int)strtol(p + 10, NULL, 10);
        } else if (strncmp(p, "// model:", 9) == 0) {
            meta->is_gidney = (strstr(p, "gidney_and") != NULL);
        } else if (strncmp(p, "// mapping:", 11) == 0) {
            meta->is_c2 = (strstr(p, "C2_out_of_place_xor") != NULL);
        } else if (strncmp(p, "// in_wires:", 12) == 0) {
            parse_csv_ints(p + 12, meta->in_wires, meta->n_bits);
        } else if (strncmp(p, "// out_wires:", 13) == 0) {
            parse_csv_ints(p + 13, meta->out_wires, meta->n_bits);
        } else if (strncmp(p, "// metrics:", 11) == 0) {
            int parsed = sscanf(
                p + 11,
                " x=%d cnot=%d toffoli=%d and=%d and_dg=%d td=%d fd=%d g_td=%d g_par=%d w_ct=%d t=%d",
                &meta->c_x, &meta->c_cnot, &meta->c_toff, &meta->c_and, &meta->c_and_dg,
                &meta->c_td, &meta->c_fd, &meta->c_g_td, &meta->c_g_par, &meta->c_w_ct, &meta->c_t
            );
            if (parsed != 11) {
                fprintf(stderr, "FATAL: could not parse metrics header in %s\n", path);
                exit(1);
            }
        } else if (strncmp(p, "//", 2) == 0) {
            continue;
        } else if (strncmp(p, "qreg q[", 7) == 0) {
            if (sscanf(p, "qreg q[%d];", &meta->width) != 1) exit(1);
            saw_qreg = 1;
        } else {
            Gate g;
            g.a = g.b = g.c = -1;
            if (sscanf(p, "x q[%d];", &g.a) == 1) {
                g.op = OP_X;
            } else if (sscanf(p, "cx q[%d],q[%d];", &g.a, &g.b) == 2) {
                g.op = OP_CNOT;
            } else if (sscanf(p, "ccx q[%d],q[%d],q[%d];", &g.a, &g.b, &g.c) == 3) {
                g.op = OP_TOFFOLI;
            } else if (sscanf(p, "gidney_and q[%d],q[%d],q[%d];", &g.a, &g.b, &g.c) == 3) {
                g.op = OP_AND;
            } else if (sscanf(p, "gidney_and_dg q[%d],q[%d],q[%d];", &g.a, &g.b, &g.c) == 3) {
                g.op = OP_AND_DG;
            } else {
                fprintf(stderr, "FATAL: unrecognized OpenQASM instruction in %s: %s", path, p);
                exit(1);
            }
            if (meta->n_gates >= MAX_GATES) exit(1);
            gates[meta->n_gates++] = g;
        }
    }
    fclose(f);
    if (!saw_openqasm || !saw_qreg || meta->width <= 0 || meta->n_gates <= 0) {
        fprintf(stderr, "FATAL: malformed OpenQASM file %s\n", path);
        exit(1);
    }
}

typedef struct {
    int td;
    int max_par;
    int w_ct;
} GidneySimResult;

static GidneySimResult simulate_circuit(
    const char *fname,
    int n_bits, int width, int is_gidney,
    const int *in_wires, const int *out_wires,
    const Gate *gates, int n_gates,
    const uint8_t *expected_sbox, int b_init
) {
    int n_inputs = 1 << n_bits;
    Bits256 ones;
    if (n_bits == 8) {
        ones.w[0] = ones.w[1] = ones.w[2] = ones.w[3] = ~0ULL;
    } else {
        ones.w[0] = ~0ULL;
        ones.w[1] = ones.w[2] = ones.w[3] = 0ULL;
    }

    Bits256 state[MAX_WIDTH];
    memset(state, 0, sizeof(state));
    for (int x = 0; x < n_inputs; x++) {
        for (int bit = 0; bit < n_bits; bit++) {
            if ((x >> bit) & 1) b256_set(&state[in_wires[bit]], x);
        }
    }
    if (b_init != 0) {
        for (int bit = 0; bit < n_bits; bit++) {
            if ((b_init >> bit) & 1) state[out_wires[bit]] = ones;
        }
    }

    int t_layer_q[MAX_WIDTH];
    memset(t_layer_q, 0, sizeof(t_layer_q));
    int layer_and_cnt[MAX_LAYERS];
    uint8_t layer_touched[MAX_LAYERS][MAX_WIDTH];
    uint8_t layer_nonzero[MAX_LAYERS][MAX_WIDTH];
    memset(layer_and_cnt, 0, sizeof(layer_and_cnt));
    memset(layer_touched, 0, sizeof(layer_touched));
    memset(layer_nonzero, 0, sizeof(layer_nonzero));
    int n_layers = 0;

    for (int gi = 0; gi < n_gates; gi++) {
        Gate g = gates[gi];
        if (g.op == OP_X) {
            if (g.a < 0 || g.a >= width) exit(1);
            state[g.a] = b256_xor(state[g.a], ones);
        } else if (g.op == OP_CNOT) {
            if (g.a < 0 || g.a >= width || g.b < 0 || g.b >= width || g.a == g.b) exit(1);
            state[g.b] = b256_xor(state[g.b], state[g.a]);
            if (is_gidney) {
                int d = max2(t_layer_q[g.a], t_layer_q[g.b]);
                t_layer_q[g.a] = t_layer_q[g.b] = d;
            }
        } else if (g.op == OP_TOFFOLI) {
            if (is_gidney) exit(1);
            if (g.a < 0 || g.a >= width || g.b < 0 || g.b >= width || g.c < 0 || g.c >= width) exit(1);
            if (g.a == g.b || g.a == g.c || g.b == g.c) exit(1);
            state[g.c] = b256_xor(state[g.c], b256_and(state[g.a], state[g.b]));
        } else if (g.op == OP_AND) {
            if (!is_gidney) exit(1);
            if (g.a < 0 || g.a >= width || g.b < 0 || g.b >= width || g.c < 0 || g.c >= width) exit(1);
            if (g.a == g.b || g.a == g.c || g.b == g.c) exit(1);
            if (!b256_is_zero(state[g.c])) {
                fprintf(stderr, "FATAL %s: gidney_and gate %d target wire %d not |0>!\n", fname, gi, g.c);
                exit(1);
            }
            int d = max3(t_layer_q[g.a], t_layer_q[g.b], t_layer_q[g.c]) + 1;
            if (d > MAX_LAYERS) exit(1);
            if (d > n_layers) n_layers = d;
            t_layer_q[g.a] = t_layer_q[g.b] = t_layer_q[g.c] = d;
            layer_and_cnt[d - 1]++;
            layer_touched[d - 1][g.a] = 1;
            layer_touched[d - 1][g.b] = 1;
            layer_touched[d - 1][g.c] = 1;
            for (int q = 0; q < width; q++) {
                if (!b256_is_zero(state[q])) layer_nonzero[d - 1][q] = 1;
            }
            state[g.c] = b256_and(state[g.a], state[g.b]);
        } else if (g.op == OP_AND_DG) {
            if (!is_gidney) exit(1);
            if (g.a < 0 || g.a >= width || g.b < 0 || g.b >= width || g.c < 0 || g.c >= width) exit(1);
            if (g.a == g.b || g.a == g.c || g.b == g.c) exit(1);
            state[g.c] = b256_xor(state[g.c], b256_and(state[g.a], state[g.b]));
            if (!b256_is_zero(state[g.c])) {
                fprintf(stderr, "FATAL %s: gidney_and_dg gate %d target wire %d not uncomputed to |0>!\n", fname, gi, g.c);
                exit(1);
            }
            int d = max3(t_layer_q[g.a], t_layer_q[g.b], t_layer_q[g.c]);
            t_layer_q[g.a] = t_layer_q[g.b] = t_layer_q[g.c] = d;
        }
    }

    int is_io[MAX_WIDTH];
    memset(is_io, 0, sizeof(is_io));
    for (int i = 0; i < n_bits; i++) {
        is_io[in_wires[i]] = 1;
        is_io[out_wires[i]] = 1;
    }

    for (int x = 0; x < n_inputs; x++) {
        int got_out = 0, got_in = 0;
        for (int bit = 0; bit < n_bits; bit++) {
            got_out |= b256_get(state[out_wires[bit]], x) << bit;
            got_in  |= b256_get(state[in_wires[bit]], x) << bit;
        }
        int exp = expected_sbox[x] ^ b_init;
        if (got_out != exp || got_in != x) {
            fprintf(stderr, "FATAL %s: mismatch at x=%d b=%d (got_out=%d exp=%d got_in=%d)\n",
                    fname, x, b_init, got_out, exp, got_in);
            exit(1);
        }
    }
    for (int q = 0; q < width; q++) {
        if (!is_io[q] && !b256_is_zero(state[q])) {
            fprintf(stderr, "FATAL %s: ancilla %d not |0> for b=%d\n", fname, q, b_init);
            exit(1);
        }
    }

    int max_par = 0, max_extra = 0;
    for (int l = 0; l < n_layers; l++) {
        if (layer_and_cnt[l] > max_par) max_par = layer_and_cnt[l];
        int free_clean = 0;
        for (int q = 0; q < width; q++) {
            if (!layer_touched[l][q] && !layer_nonzero[l][q]) free_clean++;
        }
        int extra = layer_and_cnt[l] > free_clean ? (layer_and_cnt[l] - free_clean) : 0;
        if (extra > max_extra) max_extra = extra;
    }

    GidneySimResult res;
    res.td = n_layers;
    res.max_par = max_par;
    res.w_ct = width + max_extra;
    return res;
}

static void verify_qasm(const char *path) {
    QasmMeta m;
    static Gate gates[MAX_GATES];
    parse_qasm_file(path, &m, gates);
    const uint8_t *expected = (m.n_bits == 8) ? AES_SBOX : DILLON_2010;

    GidneySimResult r0 = simulate_circuit(
        path, m.n_bits, m.width, m.is_gidney, m.in_wires, m.out_wires, gates, m.n_gates, expected, 0
    );
    if (m.is_c2) {
        int all_ones = (1 << m.n_bits) - 1;
        GidneySimResult ra = simulate_circuit(
            path, m.n_bits, m.width, m.is_gidney, m.in_wires, m.out_wires, gates, m.n_gates, expected, all_ones
        );
        if (m.is_gidney && ra.w_ct > r0.w_ct) r0.w_ct = ra.w_ct;
        for (int bit = 0; bit < m.n_bits; bit++) {
            GidneySimResult rb = simulate_circuit(
                path, m.n_bits, m.width, m.is_gidney, m.in_wires, m.out_wires, gates, m.n_gates, expected, 1 << bit
            );
            if (m.is_gidney && rb.w_ct > r0.w_ct) r0.w_ct = rb.w_ct;
            GidneySimResult rc = simulate_circuit(
                path, m.n_bits, m.width, m.is_gidney, m.in_wires, m.out_wires, gates, m.n_gates, expected, all_ones ^ (1 << bit)
            );
            if (m.is_gidney && rc.w_ct > r0.w_ct) r0.w_ct = rc.w_ct;
        }
    }

    int n_x = 0, n_cnot = 0, n_toff = 0, n_and = 0, n_and_dg = 0;
    int full_dp[MAX_WIDTH] = {0}, toff_dp[MAX_WIDTH] = {0};
    for (int i = 0; i < m.n_gates; i++) {
        Gate g = gates[i];
        if (g.op == OP_X) {
            n_x++; full_dp[g.a]++;
        } else if (g.op == OP_CNOT) {
            n_cnot++;
            int fd = max2(full_dp[g.a], full_dp[g.b]) + 1;
            full_dp[g.a] = full_dp[g.b] = fd;
            int td = max2(toff_dp[g.a], toff_dp[g.b]);
            toff_dp[g.a] = toff_dp[g.b] = td;
        } else if (g.op == OP_TOFFOLI) {
            n_toff++;
            int fd = max3(full_dp[g.a], full_dp[g.b], full_dp[g.c]) + 1;
            full_dp[g.a] = full_dp[g.b] = full_dp[g.c] = fd;
            int td = max3(toff_dp[g.a], toff_dp[g.b], toff_dp[g.c]) + 1;
            toff_dp[g.a] = toff_dp[g.b] = toff_dp[g.c] = td;
        } else if (g.op == OP_AND) {
            n_and++;
            int fd = max3(full_dp[g.a], full_dp[g.b], full_dp[g.c]) + 1;
            full_dp[g.a] = full_dp[g.b] = full_dp[g.c] = fd;
            int td = max3(toff_dp[g.a], toff_dp[g.b], toff_dp[g.c]) + 1;
            toff_dp[g.a] = toff_dp[g.b] = toff_dp[g.c] = td;
        } else if (g.op == OP_AND_DG) {
            n_and_dg++;
            int fd = max3(full_dp[g.a], full_dp[g.b], full_dp[g.c]) + 1;
            full_dp[g.a] = full_dp[g.b] = full_dp[g.c] = fd;
            int td = max3(toff_dp[g.a], toff_dp[g.b], toff_dp[g.c]);
            toff_dp[g.a] = toff_dp[g.b] = toff_dp[g.c] = td;
        }
    }
    int td_val = 0, fd_val = 0;
    for (int q = 0; q < m.width; q++) {
        if (toff_dp[q] > td_val) td_val = toff_dp[q];
        if (full_dp[q] > fd_val) fd_val = full_dp[q];
    }

    if (m.c_x != n_x || m.c_cnot != n_cnot || m.c_toff != n_toff ||
        m.c_and != n_and || m.c_and_dg != n_and_dg ||
        m.c_td != td_val || m.c_fd != fd_val ||
        m.c_g_td != (m.is_gidney ? r0.td : td_val) ||
        m.c_g_par != (m.is_gidney ? r0.max_par : 0) ||
        m.c_w_ct != (m.is_gidney ? r0.w_ct : m.width) ||
        m.c_t != 4 * n_and) {
        fprintf(stderr, "FATAL: OpenQASM metric mismatch in %s\n", path);
        exit(1);
    }

    int w_eff = m.is_gidney ? r0.w_ct : m.width;
    int td_eff = m.is_gidney ? r0.td : td_val;
    printf("  [OK] %-40s %-2s  W=%2d  W_CT=%2d  T/A=%2d/%2d/%2d  TD=%2d  CNOT=%4d  FD=%3d  TD*W=%3d\n",
           path + 5, m.is_c2 ? "C2" : "C1", m.width, w_eff,
           n_toff, n_and, n_and_dg, td_eff, n_cnot, fd_val, td_eff * w_eff);
}

int main(void) {
    init_standards();
    printf("=== Verifier 2 (Strict C99, DECOUPLED: parses qasm/*.qasm directly, zero JSON): 19 circuits ===\n");
    for (int i = 0; i < 19; i++) {
        verify_qasm(QASM_FILES[i]);
    }
    printf("\n[PASS] Algebraic FIPS-197 AES (GF(2^8)) & Dillon 2010 Open Butterfly (GF(2^3), APN delta=2) derived from scratch.\n");
    printf("[PASS] C99 decoupled OpenQASM 2.0 verification: 19/19 quantum circuits PASSED (zero JSON, zero floats).\n");
    return 0;
}
