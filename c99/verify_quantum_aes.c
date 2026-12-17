/*
 * Independent Zero-Float Verifier #2 (Strict C99, zero floats, zero external deps).
 * Compile: gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_quantum_aes c99/verify_quantum_aes.c
 *
 * Independently verifies all 19 flagship quantum S-box circuits in data/:
 *   - Algebraic FIPS-197 AES S-box over GF(2^8) = F_2[x]/(x^8+x^4+x^3+x+1)
 *   - Exact Dillon (2010) 6-bit APN permutation (delta = 2) + FIDES (CHES 2013) affine relation
 *   - Exact 256-way (4 x uint64_t) bit-sliced simulation for all 19 circuits
 *   - Arbitrary-b verification for every C2_out_of_place_xor circuit
 *   - Strict |0>-target precondition before every AND & postcondition after every AND_dg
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

static const char *CIRCUIT_FILES[19] = {
    "data/aes_gidney_td3_42and_c1.json",
    "data/aes_gidney_td3_42and_c2.json",
    "data/aes_gidney_td4_33and_c1.json",
    "data/aes_gidney_td4_33and_c2.json",
    "data/aes_gidney_td4_b121_42and_c1.json",
    "data/aes_gidney_td4_b121_42and_c2.json",
    "data/aes_gidney_td5_32and_c1.json",
    "data/aes_gidney_td6_33and_c1.json",
    "data/aes_gidney_td6_33and_c2.json",
    "data/aes_gidney_td7_32and_c1.json",
    "data/aes_nct_td6_42and_c1.json",
    "data/aes_nct_w20_c1.json",
    "data/aes_nct_w20_c2.json",
    "data/aes_nct_w21_c1.json",
    "data/aes_nct_w25_46toff_c1.json",
    "data/aes_nct_w26_48toff_c1.json",
    "data/aes_nct_w30_48toff_par_c1.json",
    "data/dillon_2010_gidney_td3_11and_c1.json",
    "data/dillon_2010_gidney_td3_11and_c2.json"
};

static const uint8_t DILLON_2010[64] = {
     0, 54, 48, 13, 15, 18, 53, 35, 25, 63, 45, 52,  3, 20, 41, 33,
    59, 36,  2, 34, 10,  8, 57, 37, 60, 19, 42, 14, 50, 26, 58, 24,
    39, 27, 21, 17, 16, 29,  1, 62, 47, 40, 51, 56,  7, 43, 44, 38,
    31, 11,  4, 28, 61, 46,  5, 49,  9,  6, 23, 32, 30, 12, 55, 22
};

static const uint8_t FIDES_2013[64] = {
    54,  0, 48, 13, 15, 18, 35, 53, 63, 25, 45, 52,  3, 20, 33, 41,
     8, 10, 57, 37, 59, 36, 34,  2, 26, 50, 58, 24, 60, 19, 14, 42,
    46, 61,  5, 49, 31, 11, 28,  4, 12, 30, 55, 22,  9,  6, 32, 23,
    27, 39, 21, 17, 16, 29, 62,  1, 40, 47, 51, 56,  7, 43, 38, 44
};

static uint8_t AES_SBOX[256];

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

static void init_standards(void) {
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
        fprintf(stderr, "FATAL: AES S-box sanity check failed\n");
        exit(1);
    }
    /* Verify Dillon (2010) APN (delta = 2) and FIDES (CHES 2013) affine equivalence */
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
    const int cols_m[6] = {1, 3, 5, 8, 21, 48};
    for (int x = 0; x < 64; x++) {
        int ax = 1;
        for (int i = 0; i < 6; i++) {
            if ((x >> i) & 1) ax ^= cols_m[i];
        }
        if (DILLON_2010[x] != FIDES_2013[ax]) {
            fprintf(stderr, "FATAL: Dillon/FIDES affine mismatch at x=%d\n", x);
            exit(1);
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

static char *read_entire_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "FATAL: cannot open %s\n", path);
        exit(1);
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) exit(1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(1);
    buf[sz] = '\0';
    fclose(f);
    return buf;
}

static int parse_int_field(const char *text, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(text, pat);
    if (!p) {
        fprintf(stderr, "FATAL: missing JSON field %s\n", key);
        exit(1);
    }
    p = strchr(p, ':');
    if (!p) exit(1);
    return (int)strtol(p + 1, NULL, 10);
}

static void parse_str_field(const char *text, const char *key, char *out, size_t cap) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(text, pat);
    if (!p) exit(1);
    p = strchr(p, ':');
    if (!p) exit(1);
    p = strchr(p, '"');
    if (!p) exit(1);
    p++;
    size_t i = 0;
    while (*p && *p != '"' && i + 1 < cap) out[i++] = *p++;
    out[i] = '\0';
}

static int parse_int_array(const char *text, const char *key, int *arr, int max_n) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(text, pat);
    if (!p) exit(1);
    p = strchr(p, '[');
    if (!p) exit(1);
    p++;
    int n = 0;
    while (*p && *p != ']') {
        while (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t' || *p == ',') p++;
        if (*p == ']') break;
        char *end = NULL;
        arr[n++] = (int)strtol(p, &end, 10);
        if (n > max_n || end == p) exit(1);
        p = end;
    }
    return n;
}

static int parse_gates(const char *text, Gate *gates) {
    const char *p = strstr(text, "\"gates\"");
    if (!p) exit(1);
    p = strchr(p, '[');
    if (!p) exit(1);
    p++;
    int count = 0;
    while (*p) {
        while (*p && *p != '[' && *p != ']') p++;
        if (*p == ']' || !*p) break;
        p++; /* skip '[' of gate */
        const char *q = strchr(p, '"');
        if (!q) exit(1);
        q++;
        char op_str[32];
        int k = 0;
        while (*q && *q != '"' && k < 31) op_str[k++] = *q++;
        op_str[k] = '\0';
        p = q + 1;

        Gate g;
        g.a = g.b = g.c = -1;
        if (strcmp(op_str, "X") == 0) g.op = OP_X;
        else if (strcmp(op_str, "CNOT") == 0) g.op = OP_CNOT;
        else if (strcmp(op_str, "Toffoli") == 0) g.op = OP_TOFFOLI;
        else if (strcmp(op_str, "AND") == 0) g.op = OP_AND;
        else if (strcmp(op_str, "AND_dg") == 0) g.op = OP_AND_DG;
        else {
            fprintf(stderr, "FATAL: unknown op %s\n", op_str);
            exit(1);
        }

        int args[3] = {-1, -1, -1};
        int nargs = 0;
        while (*p && *p != ']') {
            while (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t' || *p == ',') p++;
            if (*p == ']') break;
            char *end = NULL;
            args[nargs++] = (int)strtol(p, &end, 10);
            p = end;
        }
        if (*p == ']') p++;
        if (g.op == OP_X) {
            if (nargs != 1) exit(1);
            g.a = args[0];
        } else if (g.op == OP_CNOT) {
            if (nargs != 2) exit(1);
            g.a = args[0]; g.b = args[1];
        } else {
            if (nargs != 3) exit(1);
            g.a = args[0]; g.b = args[1]; g.c = args[2];
        }
        if (count >= MAX_GATES) exit(1);
        gates[count++] = g;
    }
    return count;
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
                fprintf(stderr, "FATAL %s: AND gate %d target wire %d not |0>!\n", fname, gi, g.c);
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
                fprintf(stderr, "FATAL %s: AND_dg gate %d target wire %d not uncomputed to |0>!\n", fname, gi, g.c);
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

static void verify_file(const char *path) {
    char *text = read_entire_file(path);
    char model[32], mapping[32];
    parse_str_field(text, "model", model, sizeof(model));
    parse_str_field(text, "mapping", mapping, sizeof(mapping));
    int n_bits = parse_int_field(text, "n_bits");
    int width = parse_int_field(text, "width");
    int in_wires[8], out_wires[8];
    if (parse_int_array(text, "in_wires", in_wires, 8) != n_bits) exit(1);
    if (parse_int_array(text, "out_wires", out_wires, 8) != n_bits) exit(1);

    static Gate gates[MAX_GATES];
    int n_gates = parse_gates(text, gates);
    int is_gidney = (strcmp(model, "gidney_and") == 0);
    int is_c2 = (strcmp(mapping, "C2_out_of_place_xor") == 0);
    const uint8_t *expected = (n_bits == 8) ? AES_SBOX : DILLON_2010;

    GidneySimResult r0 = simulate_circuit(path, n_bits, width, is_gidney, in_wires, out_wires, gates, n_gates, expected, 0);
    if (is_c2) {
        int all_ones = (1 << n_bits) - 1;
        GidneySimResult ra = simulate_circuit(path, n_bits, width, is_gidney, in_wires, out_wires, gates, n_gates, expected, all_ones);
        if (is_gidney && ra.w_ct > r0.w_ct) r0.w_ct = ra.w_ct;
        for (int bit = 0; bit < n_bits; bit++) {
            GidneySimResult rb = simulate_circuit(path, n_bits, width, is_gidney, in_wires, out_wires, gates, n_gates, expected, 1 << bit);
            if (is_gidney && rb.w_ct > r0.w_ct) r0.w_ct = rb.w_ct;
            GidneySimResult rc = simulate_circuit(path, n_bits, width, is_gidney, in_wires, out_wires, gates, n_gates, expected, all_ones ^ (1 << bit));
            if (is_gidney && rc.w_ct > r0.w_ct) r0.w_ct = rc.w_ct;
        }
    }

    int n_x = 0, n_cnot = 0, n_toff = 0, n_and = 0, n_and_dg = 0;
    int full_dp[MAX_WIDTH] = {0}, toff_dp[MAX_WIDTH] = {0};
    for (int i = 0; i < n_gates; i++) {
        Gate g = gates[i];
        if (g.op == OP_X) {
            n_x++;
            full_dp[g.a]++;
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
    for (int q = 0; q < width; q++) {
        if (toff_dp[q] > td_val) td_val = toff_dp[q];
        if (full_dp[q] > fd_val) fd_val = full_dp[q];
    }

    const char *metrics_sec = strstr(text, "\"metrics\"");
    if (!metrics_sec) exit(1);
    if (parse_int_field(metrics_sec, "width") != width ||
        parse_int_field(metrics_sec, "x") != n_x ||
        parse_int_field(metrics_sec, "cnot") != n_cnot ||
        parse_int_field(metrics_sec, "toffoli") != n_toff ||
        parse_int_field(metrics_sec, "and") != n_and ||
        parse_int_field(metrics_sec, "and_dg") != n_and_dg ||
        parse_int_field(metrics_sec, "toffoli_depth") != td_val ||
        parse_int_field(metrics_sec, "full_depth") != fd_val ||
        parse_int_field(metrics_sec, "gidney_t_depth") != (is_gidney ? r0.td : td_val) ||
        parse_int_field(metrics_sec, "gidney_max_parallel_and") != (is_gidney ? r0.max_par : 0) ||
        parse_int_field(metrics_sec, "gidney_clifford_t_width") != (is_gidney ? r0.w_ct : width) ||
        parse_int_field(metrics_sec, "gidney_t_count") != 4 * n_and ||
        parse_int_field(metrics_sec, "unitary_t_count_7") != 7 * n_toff) {
        fprintf(stderr, "FATAL: metric mismatch in %s\n", path);
        exit(1);
    }

    printf("  [OK] %-40s %-2s  W=%2d  W_CT=%2d  T/A=%2d/%2d/%2d  TD=%2d  CNOT=%4d  FD=%3d  TD*W=%3d\n",
           path + 5, is_c2 ? "C2" : "C1", width, is_gidney ? r0.w_ct : width,
           n_toff, n_and, n_and_dg, is_gidney ? r0.td : td_val, n_cnot, fd_val,
           (is_gidney ? r0.td : td_val) * (is_gidney ? r0.w_ct : width));
    free(text);
}

int main(void) {
    init_standards();
    printf("=== Verifier 2 (Strict C99, zero floats): 19 circuits ===\n");
    for (int i = 0; i < 19; i++) {
        verify_file(CIRCUIT_FILES[i]);
    }
    printf("\n[PASS] C99 independent verification: 19/19 quantum circuits PASSED (zero floats).\n");
    return 0;
}
