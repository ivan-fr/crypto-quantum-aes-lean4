/*
 * Independent Decoupled Zero-Float Verifier #2 (Strict C99, zero floats, zero external deps).
 * DECOUPLED INPUT FORMAT: Parses executable OpenQASM 2.0 files in qasm/ DIRECTLY (zero reads from data/ JSON!).
 * Compile: gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_quantum_aes c99/verify_quantum_aes.c
 *
 * Independently verifies all 19 flagship quantum S-box circuits from qasm/ (OpenQASM 2.0):
 *   - Algebraic FIPS-197 AES S-box from scratch over GF(2^8) = F_2[x]/(x^8+x^4+x^3+x+1) + 0x63
 *   - Algebraic Dillon (2010) 6-bit APN permutation from scratch via GF(2^3) Open Butterfly (zero lookup table!)
 *   - Zero-stub OpenQASM 2.0 enforcement: rejects any `gate gidney_and_dg` stub, requires `creg m[1];` on Gidney files
 *   - Dynamic exact Z[omega][1/2] 3-qubit state-vector interpreter (zero floats, exact 64-bit integer cyclotomic ring):
 *       * Parses and executes the actual `gate gidney_and a,b,t { ... }` Clifford+T body from every Gidney .qasm file,
 *         verifying |a,b,0> -> |a,b,a&b> with exact +1 phase, 0 phase error, and T+Tdg count == 4
 *       * Parses and executes every inline 4-statement measurement-uncomputation block
 *         (h q[t]; measure q[t] -> m[0]; if (m == 1) x q[t]; if (m == 1) cz q[a],q[b];),
 *         verifying exact Born-rule P(m=0) = P(m=1) = 1/2 and exact phase-free recovery |a,b,a&b> -> |a,b,0>
 *   - Exact 256-way (4 x uint64_t) bit-sliced simulation for all 19 OpenQASM 2.0 circuits
 *   - Arbitrary-b verification for every C2_out_of_place_xor circuit
 *   - Strict |0>-target precondition before every gidney_and & postcondition after every measurement-uncompute block
 *   - Exact physical Clifford+T width W_CT, T-count, T-depth, Toffoli-depth, Full-depth, gate counts
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_WIDTH 128
#define MAX_GATES 4096
#define MAX_LAYERS 64
#define MAX_GATE_BODY 64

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

/* Exact dyadic cyclotomic ring Z[omega][1/2], omega = e^{i*pi/4}, omega^4 = -1.
 * Value = (c0 + c1*omega + c2*omega^2 + c3*omega^3) / 2^k. */
typedef struct {
    int64_t c0, c1, c2, c3;
    int k;
} Dyc;

typedef enum {
    PRIM_H = 0,
    PRIM_T,
    PRIM_TDG,
    PRIM_S,
    PRIM_SDG,
    PRIM_X,
    PRIM_Z,
    PRIM_CX,
    PRIM_CZ,
    PRIM_MEASURE
} PrimOpKind;

typedef struct {
    PrimOpKind kind;
    int cond_m; /* -1 = unconditional, 0 = if (m == 0), 1 = if (m == 1) */
    int q0;
    int q1;     /* unused (-1) for 1-qubit gates and measure */
} PrimOp;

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

/* --- Exact Z[omega][1/2] Arithmetic (Zero Floats) --- */

static Dyc dyc_make(int64_t c0, int64_t c1, int64_t c2, int64_t c3, int k) {
    Dyc z;
    if (c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0) {
        z.c0 = z.c1 = z.c2 = z.c3 = 0;
        z.k = 0;
        return z;
    }
    while (k > 0 && (c0 % 2 == 0) && (c1 % 2 == 0) && (c2 % 2 == 0) && (c3 % 2 == 0)) {
        c0 /= 2;
        c1 /= 2;
        c2 /= 2;
        c3 /= 2;
        k--;
    }
    z.c0 = c0;
    z.c1 = c1;
    z.c2 = c2;
    z.c3 = c3;
    z.k = k;
    return z;
}

static int dyc_eq(Dyc a, Dyc b) {
    return a.c0 == b.c0 && a.c1 == b.c1 && a.c2 == b.c2 && a.c3 == b.c3 && a.k == b.k;
}

static Dyc dyc_neg(Dyc a) {
    return dyc_make(-a.c0, -a.c1, -a.c2, -a.c3, a.k);
}

static int64_t scale_pow2(int64_t v, int sh) {
    for (int i = 0; i < sh; i++) v *= 2;
    return v;
}

static Dyc dyc_add(Dyc a, Dyc b) {
    if (a.k >= b.k) {
        int sh = a.k - b.k;
        return dyc_make(
            a.c0 + scale_pow2(b.c0, sh),
            a.c1 + scale_pow2(b.c1, sh),
            a.c2 + scale_pow2(b.c2, sh),
            a.c3 + scale_pow2(b.c3, sh),
            a.k
        );
    }
    int sh = b.k - a.k;
    return dyc_make(
        scale_pow2(a.c0, sh) + b.c0,
        scale_pow2(a.c1, sh) + b.c1,
        scale_pow2(a.c2, sh) + b.c2,
        scale_pow2(a.c3, sh) + b.c3,
        b.k
    );
}

static Dyc dyc_sub(Dyc a, Dyc b) {
    return dyc_add(a, dyc_neg(b));
}

static Dyc dyc_mul(Dyc a, Dyc b) {
    return dyc_make(
        a.c0 * b.c0 - a.c1 * b.c3 - a.c2 * b.c2 - a.c3 * b.c1,
        a.c0 * b.c1 + a.c1 * b.c0 - a.c2 * b.c3 - a.c3 * b.c2,
        a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 - a.c3 * b.c3,
        a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0,
        a.k + b.k
    );
}

static Dyc dyc_conj(Dyc a) {
    return dyc_make(a.c0, -a.c3, -a.c2, -a.c1, a.k);
}

static Dyc dyc_norm_sq(Dyc a) {
    return dyc_mul(a, dyc_conj(a));
}

/* Exact 3-qubit state-vector interpreter over Z[omega][1/2].
 * Basis index s = (q2 << 2) | (q1 << 1) | q0. */
static void apply_prim3(Dyc st[8], PrimOp op, int m_reg, int *saw_meas, Dyc *meas_prob) {
    const Dyc D_ZERO = dyc_make(0, 0, 0, 0, 0);
    const Dyc D_OMEGA = dyc_make(0, 1, 0, 0, 0);
    const Dyc D_OMEGA_INV = dyc_make(0, 0, 0, -1, 0);
    const Dyc D_I = dyc_make(0, 0, 1, 0, 0);
    const Dyc D_NEG_I = dyc_make(0, 0, -1, 0, 0);
    const Dyc D_NEG_ONE = dyc_make(-1, 0, 0, 0, 0);
    const Dyc D_SQRT2 = dyc_make(0, 1, 0, -1, 0);
    const Dyc D_INV_SQRT2 = dyc_make(0, 1, 0, -1, 1);

    if (op.cond_m >= 0 && op.cond_m != m_reg) return;

    Dyc out[8];
    if (op.kind == PRIM_H) {
        int mask = 1 << op.q0;
        for (int s = 0; s < 8; s++) {
            if (s & mask) {
                out[s] = dyc_mul(D_INV_SQRT2, dyc_sub(st[s ^ mask], st[s]));
            } else {
                out[s] = dyc_mul(D_INV_SQRT2, dyc_add(st[s], st[s ^ mask]));
            }
        }
        memcpy(st, out, sizeof(out));
    } else if (op.kind == PRIM_X) {
        int mask = 1 << op.q0;
        for (int s = 0; s < 8; s++) out[s] = st[s ^ mask];
        memcpy(st, out, sizeof(out));
    } else if (op.kind == PRIM_T || op.kind == PRIM_TDG ||
               op.kind == PRIM_S || op.kind == PRIM_SDG || op.kind == PRIM_Z) {
        Dyc phase = D_OMEGA;
        if (op.kind == PRIM_TDG) phase = D_OMEGA_INV;
        else if (op.kind == PRIM_S) phase = D_I;
        else if (op.kind == PRIM_SDG) phase = D_NEG_I;
        else if (op.kind == PRIM_Z) phase = D_NEG_ONE;
        int mask = 1 << op.q0;
        for (int s = 0; s < 8; s++) {
            if (s & mask) st[s] = dyc_mul(phase, st[s]);
        }
    } else if (op.kind == PRIM_CX) {
        int cmask = 1 << op.q0;
        int tmask = 1 << op.q1;
        for (int s = 0; s < 8; s++) {
            out[s] = (s & cmask) ? st[s ^ tmask] : st[s];
        }
        memcpy(st, out, sizeof(out));
    } else if (op.kind == PRIM_CZ) {
        int m0 = 1 << op.q0;
        int m1 = 1 << op.q1;
        for (int s = 0; s < 8; s++) {
            if ((s & m0) && (s & m1)) st[s] = dyc_neg(st[s]);
        }
    } else if (op.kind == PRIM_MEASURE) {
        int mask = 1 << op.q0;
        Dyc prob = D_ZERO;
        for (int s = 0; s < 8; s++) {
            int bit = (s & mask) ? 1 : 0;
            if (bit == m_reg) {
                prob = dyc_add(prob, dyc_norm_sq(st[s]));
                out[s] = dyc_mul(D_SQRT2, st[s]); /* exact renormalization for P(m)=1/2 */
            } else {
                out[s] = D_ZERO;
            }
        }
        memcpy(st, out, sizeof(out));
        if (saw_meas) *saw_meas = 1;
        if (meas_prob) *meas_prob = prob;
    }
}

/* Dynamically verify parsed `gate gidney_and a,b,t { ... }` body in exact Z[omega][1/2] */
static void verify_parsed_gidney_and_body(const char *path, const PrimOp *body, int n_ops) {
    const Dyc D_ZERO = dyc_make(0, 0, 0, 0, 0);
    const Dyc D_ONE = dyc_make(1, 0, 0, 0, 0);
    int t_count = 0;
    for (int i = 0; i < n_ops; i++) {
        if (body[i].kind == PRIM_T || body[i].kind == PRIM_TDG) t_count++;
        if (body[i].kind == PRIM_MEASURE || body[i].cond_m >= 0) {
            fprintf(stderr, "FATAL %s: measurement/classical-if not allowed inside gate gidney_and\n", path);
            exit(1);
        }
    }
    if (t_count != 4) {
        fprintf(stderr, "FATAL %s: gate gidney_and T+Tdg count = %d (expected 4)\n", path, t_count);
        exit(1);
    }
    /* Execute parsed Clifford+T sequence on all 4 basis states |a,b,0> -> |a,b,a&b> with exact +1 phase */
    for (int a = 0; a < 2; a++) {
        for (int b = 0; b < 2; b++) {
            Dyc st[8];
            for (int s = 0; s < 8; s++) st[s] = D_ZERO;
            int in_idx = (b << 1) | a;
            int exp_idx = ((a & b) << 2) | (b << 1) | a;
            st[in_idx] = D_ONE;
            for (int i = 0; i < n_ops; i++) {
                apply_prim3(st, body[i], 0, NULL, NULL);
            }
            for (int s = 0; s < 8; s++) {
                Dyc want = (s == exp_idx) ? D_ONE : D_ZERO;
                if (!dyc_eq(st[s], want)) {
                    fprintf(stderr,
                            "FATAL %s: parsed gate gidney_and body failed Z[omega][1/2] check on |%d,%d,0> at basis %d\n",
                            path, a, b, s);
                    exit(1);
                }
            }
        }
    }
}

/* Dynamically verify a parsed 4-statement OpenQASM measurement-uncomputation block in exact Z[omega][1/2] */
static void verify_parsed_uncompute_block(const char *path, int line_no, const PrimOp ops[4]) {
    const Dyc D_ZERO = dyc_make(0, 0, 0, 0, 0);
    const Dyc D_HALF = dyc_make(1, 0, 0, 0, 1);

    /* Construct a nontrivial 4-branch superposition psi = sum_{a,b} alpha_{a,b} |a,b,a&b> */
    Dyc alpha[4];
    alpha[0] = dyc_make(1, -1, 2, 0, 1);
    alpha[1] = dyc_make(-2, 1, 0, 1, 1);
    alpha[2] = dyc_make(0, 3, -1, 2, 1);
    alpha[3] = dyc_make(2, 0, 1, -3, 1);

    Dyc psi_in[8], psi_want[8];
    for (int s = 0; s < 8; s++) {
        psi_in[s] = D_ZERO;
        psi_want[s] = D_ZERO;
    }
    Dyc norm_in = D_ZERO;
    for (int a = 0; a < 2; a++) {
        for (int b = 0; b < 2; b++) {
            int ab = (b << 1) | a;
            int idx_in = ((a & b) << 2) | ab;
            psi_in[idx_in] = alpha[ab];
            psi_want[ab] = alpha[ab];
            norm_in = dyc_add(norm_in, dyc_norm_sq(alpha[ab]));
        }
    }
    Dyc want_prob = dyc_mul(D_HALF, norm_in);

    for (int m = 0; m < 2; m++) {
        Dyc st[8];
        memcpy(st, psi_in, sizeof(st));
        int saw_meas = 0;
        Dyc prob = D_ZERO;
        for (int i = 0; i < 4; i++) {
            apply_prim3(st, ops[i], m, &saw_meas, &prob);
        }
        if (!saw_meas) {
            fprintf(stderr, "FATAL %s:%d: uncomputation block missing measure statement\n", path, line_no);
            exit(1);
        }
        if (!dyc_eq(prob, want_prob)) {
            fprintf(stderr, "FATAL %s:%d: uncomputation block Born prob != 1/2 for m=%d\n", path, line_no, m);
            exit(1);
        }
        for (int s = 0; s < 8; s++) {
            if (!dyc_eq(st[s], psi_want[s])) {
                fprintf(stderr,
                        "FATAL %s:%d: parsed OpenQASM uncomputation block failed Z[omega][1/2] recovery for m=%d at s=%d\n",
                        path, line_no, m, s);
                exit(1);
            }
        }
    }
}

/* --- From-Scratch Algebraic Cryptographic Standards --- */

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
    int gidney_and_body_ops;
    int uncompute_blocks_checked;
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

static int find_param(const char params[3][32], const char *tok) {
    for (int i = 0; i < 3; i++) {
        if (strcmp(params[i], tok) == 0) return i;
    }
    return -1;
}

static void trim_ws(char *s) {
    char *start = s;
    while (*start && isspace((unsigned char)*start)) start++;
    if (start != s) memmove(s, start, strlen(start) + 1);
    size_t len = strlen(s);
    while (len > 0 && isspace((unsigned char)s[len - 1])) s[--len] = '\0';
}

/* Parse `gate gidney_and a,b,t { h t; t t; ... }` into primitive Clifford+T ops */
static int parse_gidney_and_gate_def(const char *path, const char *line, PrimOp out_ops[MAX_GATE_BODY]) {
    const char *lbrace = strchr(line, '{');
    const char *rbrace = strchr(line, '}');
    if (!lbrace || !rbrace || rbrace < lbrace) {
        fprintf(stderr, "FATAL %s: malformed gate gidney_and definition\n", path);
        exit(1);
    }

    char header[128];
    size_t hlen = (size_t)(lbrace - line);
    if (hlen >= sizeof(header)) exit(1);
    memcpy(header, line, hlen);
    header[hlen] = '\0';

    char gname[64], plist[64];
    if (sscanf(header, "gate %63s %63s", gname, plist) != 2) {
        fprintf(stderr, "FATAL %s: cannot parse gate header: %s\n", path, header);
        exit(1);
    }
    if (strcmp(gname, "gidney_and_dg") == 0) {
        fprintf(stderr, "FATAL %s: forbidden stubbed gate gidney_and_dg is rejected!\n", path);
        exit(1);
    }
    if (strcmp(gname, "gidney_and") != 0) {
        fprintf(stderr, "FATAL %s: unexpected custom gate '%s'\n", path, gname);
        exit(1);
    }

    char params[3][32];
    int np = 0;
    char *p = plist;
    while (*p && np < 3) {
        char *comma = strchr(p, ',');
        size_t len = comma ? (size_t)(comma - p) : strlen(p);
        if (len == 0 || len >= 32) exit(1);
        memcpy(params[np], p, len);
        params[np][len] = '\0';
        trim_ws(params[np]);
        np++;
        if (!comma) break;
        p = comma + 1;
    }
    if (np != 3 || strcmp(params[0], params[1]) == 0 ||
        strcmp(params[0], params[2]) == 0 || strcmp(params[1], params[2]) == 0) {
        fprintf(stderr, "FATAL %s: gate gidney_and must declare 3 distinct parameters\n", path);
        exit(1);
    }

    char body[512];
    size_t blen = (size_t)(rbrace - lbrace - 1);
    if (blen >= sizeof(body)) exit(1);
    memcpy(body, lbrace + 1, blen);
    body[blen] = '\0';

    int n_ops = 0;
    char *cur = body;
    while (*cur) {
        char *semi = strchr(cur, ';');
        if (!semi) {
            trim_ws(cur);
            if (*cur != '\0') {
                fprintf(stderr, "FATAL %s: trailing tokens without ';' in gate gidney_and: %s\n", path, cur);
                exit(1);
            }
            break;
        }
        *semi = '\0';
        trim_ws(cur);
        if (*cur != '\0') {
            char opname[32], args[64];
            if (sscanf(cur, "%31s %63s", opname, args) != 2) {
                fprintf(stderr, "FATAL %s: malformed statement in gate gidney_and: %s\n", path, cur);
                exit(1);
            }
            if (n_ops >= MAX_GATE_BODY) exit(1);
            PrimOp op;
            op.cond_m = -1;
            op.q0 = op.q1 = -1;

            int is_2q = 0;
            if (strcmp(opname, "h") == 0) op.kind = PRIM_H;
            else if (strcmp(opname, "t") == 0) op.kind = PRIM_T;
            else if (strcmp(opname, "tdg") == 0) op.kind = PRIM_TDG;
            else if (strcmp(opname, "s") == 0) op.kind = PRIM_S;
            else if (strcmp(opname, "sdg") == 0) op.kind = PRIM_SDG;
            else if (strcmp(opname, "x") == 0) op.kind = PRIM_X;
            else if (strcmp(opname, "z") == 0) op.kind = PRIM_Z;
            else if (strcmp(opname, "cx") == 0) { op.kind = PRIM_CX; is_2q = 1; }
            else if (strcmp(opname, "cz") == 0) { op.kind = PRIM_CZ; is_2q = 1; }
            else {
                fprintf(stderr, "FATAL %s: unsupported gate '%s' inside gate gidney_and\n", path, opname);
                exit(1);
            }

            if (is_2q) {
                char *comma = strchr(args, ',');
                if (!comma) {
                    fprintf(stderr, "FATAL %s: 2-qubit gate '%s' missing comma\n", path, opname);
                    exit(1);
                }
                *comma = '\0';
                char *a0 = args;
                char *a1 = comma + 1;
                trim_ws(a0);
                trim_ws(a1);
                op.q0 = find_param(params, a0);
                op.q1 = find_param(params, a1);
                if (op.q0 < 0 || op.q1 < 0 || op.q0 == op.q1) {
                    fprintf(stderr, "FATAL %s: invalid qubit operands in gate gidney_and: %s,%s\n", path, a0, a1);
                    exit(1);
                }
            } else {
                trim_ws(args);
                op.q0 = find_param(params, args);
                if (op.q0 < 0) {
                    fprintf(stderr, "FATAL %s: invalid qubit operand '%s' in gate gidney_and\n", path, args);
                    exit(1);
                }
            }
            out_ops[n_ops++] = op;
        }
        cur = semi + 1;
    }
    if (n_ops == 0) {
        fprintf(stderr, "FATAL %s: empty gate gidney_and body\n", path);
        exit(1);
    }
    return n_ops;
}

/* Parse one OpenQASM 2.0 primitive/measurement/classical-if statement operating on global q[...] */
static int parse_qasm_uncompute_stmt(const char *line, PrimOp *op) {
    int a = -1, b = -1, cond = -1;
    char extra = '\0';
    op->cond_m = -1;
    op->q0 = op->q1 = -1;

    if (sscanf(line, "h q[%d]; %c", &a, &extra) == 1) {
        op->kind = PRIM_H; op->q0 = a; return 1;
    }
    if (sscanf(line, "x q[%d]; %c", &a, &extra) == 1) {
        op->kind = PRIM_X; op->q0 = a; return 1;
    }
    if (sscanf(line, "z q[%d]; %c", &a, &extra) == 1) {
        op->kind = PRIM_Z; op->q0 = a; return 1;
    }
    if (sscanf(line, "measure q[%d] -> m[0]; %c", &a, &extra) == 1) {
        op->kind = PRIM_MEASURE; op->q0 = a; return 1;
    }
    if (sscanf(line, "if (m == %d) x q[%d]; %c", &cond, &a, &extra) == 2 && (cond == 0 || cond == 1)) {
        op->kind = PRIM_X; op->cond_m = cond; op->q0 = a; return 1;
    }
    if (sscanf(line, "if (m == %d) z q[%d]; %c", &cond, &a, &extra) == 2 && (cond == 0 || cond == 1)) {
        op->kind = PRIM_Z; op->cond_m = cond; op->q0 = a; return 1;
    }
    if (sscanf(line, "if (m == %d) h q[%d]; %c", &cond, &a, &extra) == 2 && (cond == 0 || cond == 1)) {
        op->kind = PRIM_H; op->cond_m = cond; op->q0 = a; return 1;
    }
    if (sscanf(line, "if (m == %d) cz q[%d],q[%d]; %c", &cond, &a, &b, &extra) == 3 && (cond == 0 || cond == 1)) {
        op->kind = PRIM_CZ; op->cond_m = cond; op->q0 = a; op->q1 = b; return 1;
    }
    if (sscanf(line, "if (m == %d) cx q[%d],q[%d]; %c", &cond, &a, &b, &extra) == 3 && (cond == 0 || cond == 1)) {
        op->kind = PRIM_CX; op->cond_m = cond; op->q0 = a; op->q1 = b; return 1;
    }
    return 0;
}

static int read_next_code_line(FILE *f, char *buf, size_t sz, int *line_no) {
    while (fgets(buf, (int)sz, f)) {
        (*line_no)++;
        trim_ws(buf);
        if (buf[0] == '\0' || strncmp(buf, "//", 2) == 0) continue;
        return 1;
    }
    return 0;
}

static int map_wire3(int w, int a, int b, int t) {
    if (w == a) return 0;
    if (w == b) return 1;
    if (w == t) return 2;
    return -1;
}

static void parse_qasm_file(const char *path, QasmMeta *meta, Gate *gates) {
    FILE *f = fopen(path, "r");
    if (!f) {
        fprintf(stderr, "FATAL: cannot open %s\n", path);
        exit(1);
    }
    memset(meta, 0, sizeof(*meta));
    int saw_openqasm = 0, saw_qreg = 0, saw_creg_m1 = 0, saw_gidney_and_def = 0;
    int line_no = 0;
    char line[512];
    while (fgets(line, sizeof(line), f)) {
        line_no++;
        trim_ws(line);
        if (line[0] == '\0') continue;

        if (strncmp(line, "OPENQASM 2.0;", 13) == 0 && line[13] == '\0') {
            saw_openqasm = 1;
        } else if (strncmp(line, "include \"qelib1.inc\";", 21) == 0 && line[21] == '\0') {
            continue;
        } else if (strncmp(line, "gate ", 5) == 0) {
            PrimOp body[MAX_GATE_BODY];
            int n_ops = parse_gidney_and_gate_def(path, line, body);
            verify_parsed_gidney_and_body(path, body, n_ops);
            saw_gidney_and_def = 1;
            meta->gidney_and_body_ops = n_ops;
        } else if (strncmp(line, "// n_bits:", 10) == 0) {
            meta->n_bits = (int)strtol(line + 10, NULL, 10);
        } else if (strncmp(line, "// model:", 9) == 0) {
            meta->is_gidney = (strstr(line, "gidney_and") != NULL);
        } else if (strncmp(line, "// mapping:", 11) == 0) {
            meta->is_c2 = (strstr(line, "C2_out_of_place_xor") != NULL);
        } else if (strncmp(line, "// in_wires:", 12) == 0) {
            parse_csv_ints(line + 12, meta->in_wires, meta->n_bits);
        } else if (strncmp(line, "// out_wires:", 13) == 0) {
            parse_csv_ints(line + 13, meta->out_wires, meta->n_bits);
        } else if (strncmp(line, "// metrics:", 11) == 0) {
            int parsed = sscanf(
                line + 11,
                " x=%d cnot=%d toffoli=%d and=%d and_dg=%d td=%d fd=%d g_td=%d g_par=%d w_ct=%d t=%d",
                &meta->c_x, &meta->c_cnot, &meta->c_toff, &meta->c_and, &meta->c_and_dg,
                &meta->c_td, &meta->c_fd, &meta->c_g_td, &meta->c_g_par, &meta->c_w_ct, &meta->c_t
            );
            if (parsed != 11) {
                fprintf(stderr, "FATAL: could not parse metrics header in %s\n", path);
                exit(1);
            }
        } else if (strncmp(line, "//", 2) == 0) {
            continue;
        } else if (strncmp(line, "qreg q[", 7) == 0) {
            char extra = '\0';
            if (sscanf(line, "qreg q[%d]; %c", &meta->width, &extra) != 1) exit(1);
            saw_qreg = 1;
        } else if (strcmp(line, "creg m[1];") == 0) {
            saw_creg_m1 = 1;
        } else if (strncmp(line, "gidney_and_dg", 13) == 0) {
            fprintf(stderr, "FATAL %s:%d: forbidden stub call gidney_and_dg is rejected!\n", path, line_no);
            exit(1);
        } else if (strncmp(line, "h q[", 4) == 0) {
            if (!meta->is_gidney || !saw_creg_m1) {
                fprintf(stderr, "FATAL %s:%d: measurement-uncompute block requires gidney_and model and creg m[1];\n",
                        path, line_no);
                exit(1);
            }
            int block_start_line = line_no;
            PrimOp raw[4];
            if (!parse_qasm_uncompute_stmt(line, &raw[0])) {
                fprintf(stderr, "FATAL %s:%d: malformed uncompute stmt 1: %s\n", path, line_no, line);
                exit(1);
            }
            for (int k = 1; k < 4; k++) {
                char next_line[512];
                if (!read_next_code_line(f, next_line, sizeof(next_line), &line_no)) {
                    fprintf(stderr, "FATAL %s:%d: incomplete 4-statement measurement-uncompute block\n",
                            path, block_start_line);
                    exit(1);
                }
                if (!parse_qasm_uncompute_stmt(next_line, &raw[k])) {
                    fprintf(stderr, "FATAL %s:%d: malformed uncompute stmt %d: %s\n",
                            path, line_no, k + 1, next_line);
                    exit(1);
                }
            }
            /* Identify target wire t from the measure statement and (a,b) from the 2-qubit statement */
            int wire_t = -1, wire_a = -1, wire_b = -1;
            int n_meas = 0, n_2q = 0;
            for (int k = 0; k < 4; k++) {
                if (raw[k].kind == PRIM_MEASURE) {
                    wire_t = raw[k].q0;
                    n_meas++;
                }
                if (raw[k].kind == PRIM_CZ || raw[k].kind == PRIM_CX) {
                    wire_a = raw[k].q0;
                    wire_b = raw[k].q1;
                    n_2q++;
                }
            }
            if (n_meas != 1 || n_2q != 1 || wire_a < 0 || wire_b < 0 || wire_t < 0 ||
                wire_a == wire_b || wire_a == wire_t || wire_b == wire_t) {
                fprintf(stderr, "FATAL %s:%d: uncomputation block must have 1 measure on t and 1 2q gate on (a,b)\n",
                        path, block_start_line);
                exit(1);
            }
            /* Remap global wires (a,b,t) -> local 3-qubit wires (0,1,2) and execute in exact Z[omega][1/2]! */
            PrimOp local_ops[4];
            for (int k = 0; k < 4; k++) {
                local_ops[k] = raw[k];
                local_ops[k].q0 = map_wire3(raw[k].q0, wire_a, wire_b, wire_t);
                if (local_ops[k].q0 < 0) {
                    fprintf(stderr, "FATAL %s:%d: wire %d outside {a,b,t} in uncompute block\n",
                            path, block_start_line, raw[k].q0);
                    exit(1);
                }
                if (raw[k].q1 >= 0) {
                    local_ops[k].q1 = map_wire3(raw[k].q1, wire_a, wire_b, wire_t);
                    if (local_ops[k].q1 < 0) {
                        fprintf(stderr, "FATAL %s:%d: wire %d outside {a,b,t} in uncompute block\n",
                                path, block_start_line, raw[k].q1);
                        exit(1);
                    }
                }
            }
            verify_parsed_uncompute_block(path, block_start_line, local_ops);
            meta->uncompute_blocks_checked++;

            if (meta->n_gates >= MAX_GATES) exit(1);
            Gate g;
            g.op = OP_AND_DG;
            g.a = wire_a;
            g.b = wire_b;
            g.c = wire_t;
            gates[meta->n_gates++] = g;
        } else {
            Gate g;
            g.a = g.b = g.c = -1;
            char extra = '\0';
            if (sscanf(line, "x q[%d]; %c", &g.a, &extra) == 1) {
                g.op = OP_X;
            } else if (sscanf(line, "cx q[%d],q[%d]; %c", &g.a, &g.b, &extra) == 2) {
                g.op = OP_CNOT;
            } else if (sscanf(line, "ccx q[%d],q[%d],q[%d]; %c", &g.a, &g.b, &g.c, &extra) == 3) {
                g.op = OP_TOFFOLI;
            } else if (sscanf(line, "gidney_and q[%d],q[%d],q[%d]; %c", &g.a, &g.b, &g.c, &extra) == 3) {
                if (!saw_gidney_and_def) {
                    fprintf(stderr, "FATAL %s:%d: gidney_and used before verified gate definition\n", path, line_no);
                    exit(1);
                }
                g.op = OP_AND;
            } else {
                fprintf(stderr, "FATAL %s:%d: unrecognized OpenQASM instruction: %s\n", path, line_no, line);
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
    if (meta->is_gidney && (!saw_creg_m1 || !saw_gidney_and_def)) {
        fprintf(stderr, "FATAL: Gidney OpenQASM file %s missing creg m[1]; or gate gidney_and definition\n", path);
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
                fprintf(stderr, "FATAL %s: measurement-uncompute gate %d target wire %d not uncomputed to |0>!\n",
                        fname, gi, g.c);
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

static void verify_qasm(const char *path, int *total_gidney_defs, int *total_uncompute_blocks) {
    QasmMeta m;
    static Gate gates[MAX_GATES];
    parse_qasm_file(path, &m, gates);
    if (m.is_gidney) {
        if (total_gidney_defs) (*total_gidney_defs)++;
        if (total_uncompute_blocks) (*total_uncompute_blocks) += m.uncompute_blocks_checked;
    }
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
        m.c_t != 4 * n_and ||
        (m.is_gidney && m.uncompute_blocks_checked != n_and_dg)) {
        fprintf(stderr, "FATAL: OpenQASM metric mismatch in %s\n", path);
        exit(1);
    }

    int w_eff = m.is_gidney ? r0.w_ct : m.width;
    int td_eff = m.is_gidney ? r0.td : td_val;
    printf("  [OK] %-40s %-2s  W=%2d  W_CT=%2d  T/A=%2d/%2d/%2d  TD=%2d  CNOT=%4d  FD=%3d  TD*W=%3d\n",
           (strncmp(path, "qasm/", 5) == 0 ? path + 5 : path),
           m.is_c2 ? "C2" : "C1", m.width, w_eff,
           n_toff, n_and, n_and_dg, td_eff, n_cnot, fd_val, td_eff * w_eff);
}

int main(int argc, char **argv) {
    init_standards();
    int total_gidney_defs = 0, total_uncompute_blocks = 0;
    if (argc > 1) {
        for (int i = 1; i < argc; i++) verify_qasm(argv[i], &total_gidney_defs, &total_uncompute_blocks);
        return 0;
    }
    printf("=== Verifier 2 (Strict C99, DECOUPLED: executable OpenQASM 2.0 + exact Z[omega][1/2] interpreter): 19 circuits ===\n");
    for (int i = 0; i < 19; i++) {
        verify_qasm(QASM_FILES[i], &total_gidney_defs, &total_uncompute_blocks);
    }
    printf("\n[PASS] Algebraic FIPS-197 AES (GF(2^8)) & Dillon 2010 Open Butterfly (GF(2^3), APN delta=2) derived from scratch.\n");
    printf("[PASS] Dynamic Z[omega][1/2] execution of parsed `gate gidney_and` Clifford+T bodies (%d/%d) & all inline measurement-uncompute blocks (%d/%d): PASSED.\n",
           total_gidney_defs, total_gidney_defs, total_uncompute_blocks, total_uncompute_blocks);
    printf("[PASS] C99 decoupled executable OpenQASM 2.0 verification: 19/19 quantum circuits PASSED (zero JSON, zero floats, zero stubs).\n");
    return 0;
}
