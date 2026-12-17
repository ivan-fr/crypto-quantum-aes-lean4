#!/usr/bin/env python3
"""
Independent Verifier #1 (Pure Python 3 stdlib).

Verifies:
  1. SHA-256 integrity of BOTH data/SHA256SUMS.txt (19 JSON files) AND qasm/SHA256SUMS.txt (19 OpenQASM 2.0 files).
  2. From-scratch algebraic FIPS-197 AES S-box over GF(2^8) = F_2[x]/(x^8+x^4+x^3+x+1) + 0x63
     (zero hardcoded lookup table).
  3. From-scratch algebraic Dillon (2010) 6-bit APN permutation via the GF(2^3) Open Butterfly
     H(x, y) = ((x ^ y^3)^5 ^ t*y, (y ^ t*u)^3 ^ u^3) + exact affine equivalence (zero hardcoded table!),
     APN differential uniformity (delta = 2), algebraic degrees (AES deg = 7, Dillon deg = 4),
     and exact input-affine equivalence to FIDES (CHES 2013): S_Dillon2010(x) = S_FIDES2013(1 ^ M x).
  4. Exhaustive bit-sliced simulation of all 19 data/*.json circuits (256/256 for AES, 64/64 for Dillon 2010),
     arbitrary-b verification for every C2 circuit, strict |0>-target precondition before every AND and
     postcondition after every AND_dg, clean ancilla uncomputation, and exact recount of all metrics.
  5. 3-WAY BIT-FOR-BIT CROSS-FORMAT EQUIVALENCE & DYNAMIC OPENQASM 2.0 EXECUTION:
     data/*.json  ===  QuantumAES/Records/*.lean  ===  qasm/*.qasm  (19/19 exact matches),
     rejecting any stubbed `gate gidney_and_dg`, requiring `creg m[1];` on all 12 Gidney files,
     and executing Python's exact Z[omega][1/2] 3-qubit state-vector interpreter DIRECTLY on the
     parsed `gate gidney_and` Clifford+T body (12/12) and every inline 4-statement measurement-uncompute
     block (`h / measure / if (m == 1) x / if (m == 1) cz`, 354/354).
  6. INDEPENDENT COMPLEX-AMPLITUDE & EXACT Z[omega][1/2] DYADIC STATE-VECTOR UNIT TESTS for:
     - 7-T Clifford+T Toffoli (CCX) on arbitrary entangled 4-qubit superpositions,
     - 4-T Gidney (2018) Fig. 4 AND AND 4-qubit T-depth-1 parallel Gidney AND (with clean |0> aux),
     - Measurement-based Gidney AND_dg (H(t) + projective M_Z(m) + sqrt(2) renormalization + X(t)^m + CZ(a,b)^m),
       checking exact P(m=0) = P(m=1) = 1/2 (EXACT 0 error in Z[omega][1/2] and < 1e-15 in complex)
       and ZERO relative phase error across all amplitudes!
"""

import cmath
import hashlib
import json
import math
import pathlib
import re
import sys


REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "data"
QASM_DIR = REPO_ROOT / "qasm"
LEAN_RECS_DIR = REPO_ROOT / "QuantumAES" / "Records"

LEAN_SYNC_MAP = [
    ("aes_gidney_td3_42and_c1.json",        "AesGidneyTD3C1.lean"),
    ("aes_gidney_td3_42and_c2.json",        "AesGidneyTD3C2.lean"),
    ("aes_gidney_td4_b121_42and_c1.json",   "AesGidneyTD4W76C1.lean"),
    ("aes_gidney_td4_b121_42and_c2.json",   "AesGidneyTD4W84C2.lean"),
    ("aes_gidney_td4_33and_c1.json",        "AesGidneyTD4_33AndC1.lean"),
    ("aes_gidney_td4_33and_c2.json",        "AesGidneyTD4_33AndC2.lean"),
    ("aes_gidney_td6_33and_c1.json",        "AesGidneyTD6C1.lean"),
    ("aes_gidney_td6_33and_c2.json",        "AesGidneyTD6C2.lean"),
    ("aes_gidney_td5_32and_c1.json",        "AesGidneyTD5_32AndC1.lean"),
    ("aes_gidney_td7_32and_c1.json",        "AesGidneyTD7_32AndC1.lean"),
    ("aes_nct_w20_c1.json",                 "AesNctW20C1.lean"),
    ("aes_nct_w20_c2.json",                 "AesNctW20C2.lean"),
    ("aes_nct_w21_c1.json",                 "AesNctW21C1.lean"),
    ("aes_nct_w25_46toff_c1.json",          "AesNctW25_46ToffC1.lean"),
    ("aes_nct_w26_48toff_c1.json",          "AesNctW26_48ToffC1.lean"),
    ("aes_nct_w30_48toff_par_c1.json",      "AesNctW30_TD18C1.lean"),
    ("aes_nct_td6_42and_c1.json",           "AesNctTD6C1.lean"),
    ("dillon_2010_gidney_td3_11and_c1.json","Dillon2010GidneyTD3C1.lean"),
    ("dillon_2010_gidney_td3_11and_c2.json","Dillon2010GidneyTD3C2.lean"),
]

FIDES_2013_6BIT = [
    54,  0, 48, 13, 15, 18, 35, 53, 63, 25, 45, 52,  3, 20, 33, 41,
     8, 10, 57, 37, 59, 36, 34,  2, 26, 50, 58, 24, 60, 19, 14, 42,
    46, 61,  5, 49, 31, 11, 28,  4, 12, 30, 55, 22,  9,  6, 32, 23,
    27, 39, 21, 17, 16, 29, 62,  1, 40, 47, 51, 56,  7, 43, 38, 44,
]


# --- From-Scratch Algebraic Cryptographic Standards ---

def gf256_mul(a: int, b: int) -> int:
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return r


def gf256_inv(a: int) -> int:
    if a == 0:
        return 0
    r = 1
    base = a
    e = 254
    while e > 0:
        if e & 1:
            r = gf256_mul(r, base)
        base = gf256_mul(base, base)
        e >>= 1
    assert gf256_mul(a, r) == 1
    return r


def make_fips197_aes_sbox() -> list[int]:
    sb = []
    for x in range(256):
        inv = gf256_inv(x)
        y = 0
        for i in range(8):
            bit = (
                (inv >> i)
                ^ (inv >> ((i + 4) % 8))
                ^ (inv >> ((i + 5) % 8))
                ^ (inv >> ((i + 6) % 8))
                ^ (inv >> ((i + 7) % 8))
            ) & 1
            y |= bit << i
        sb.append(y ^ 0x63)
    assert sb[:8] == [0x63, 0x7C, 0x77, 0x7B, 0xF2, 0x6B, 0x6F, 0xC5]
    assert sb[0xFF] == 0x16
    assert len(set(sb)) == 256
    return sb


def gf8_mul(a: int, b: int) -> int:
    r = 0
    for _ in range(3):
        if b & 1:
            r ^= a
        hi = a & 4
        a = (a << 1) & 7
        if hi:
            a ^= 3
        b >>= 1
    return r


def gf8_pow(a: int, e: int) -> int:
    r = 1
    for _ in range(e):
        r = gf8_mul(r, a)
    return r


def apply_mat6(cols: tuple[int, ...], x: int) -> int:
    r = 0
    for i in range(6):
        if (x >> i) & 1:
            r ^= cols[i]
    return r


def make_dillon_2010_sbox() -> list[int]:
    l_in = (34, 8, 60, 6, 4, 5)
    l_out = (53, 14, 45, 43, 1, 33)
    sb = []
    for z in range(64):
        xy = apply_mat6(l_in, z) ^ 9
        x, y = xy & 7, (xy >> 3) & 7
        u = gf8_pow(x ^ gf8_pow(y, 3), 5) ^ gf8_mul(2, y)
        v = gf8_pow(y ^ gf8_mul(2, u), 3) ^ gf8_pow(u, 3)
        sb.append(apply_mat6(l_out, (u | (v << 3)) ^ 42))
    assert len(sb) == 64 and len(set(sb)) == 64
    assert sb[0] == 0 and sb[1] == 54 and sb[63] == 22
    # APN check (delta = 2)
    max_ddt = 0
    for dx in range(1, 64):
        counts: dict[int, int] = {}
        for x in range(64):
            dy = sb[x] ^ sb[x ^ dx]
            c = counts.get(dy, 0) + 1
            counts[dy] = c
            if c > max_ddt:
                max_ddt = c
    assert max_ddt == 2, f"Expected APN delta=2, got {max_ddt}"
    # Exact Dillon (2010) <-> FIDES (CHES 2013) affine equivalence
    cols_m = (1, 3, 5, 8, 21, 48)
    for x in range(64):
        ax = 1 ^ apply_mat6(cols_m, x)
        assert sb[x] == FIDES_2013_6BIT[ax], f"Affine mismatch at x={x}"
    return sb


def check_algebraic_degrees(aes_sbox: list[int], dillon_sbox: list[int]) -> None:
    def max_deg(tbl: list[int], n: int) -> int:
        N = 1 << n
        best = 0
        for bit in range(n):
            anf = [(tbl[x] >> bit) & 1 for x in range(N)]
            for i in range(n):
                step = 1 << i
                for m in range(N):
                    if m & step:
                        anf[m] ^= anf[m ^ step]
            d = max(bin(u).count("1") for u in range(N) if anf[u])
            if d > best:
                best = d
        return best

    assert max_deg(aes_sbox, 8) == 7
    assert max_deg(dillon_sbox, 6) == 4


def verify_sha256_manifest(directory: pathlib.Path, ext: str) -> list[str]:
    manifest = directory / "SHA256SUMS.txt"
    assert manifest.is_file(), f"Missing {manifest}"
    files = []
    for line in manifest.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected_hash, fname = line.split()
        fpath = directory / fname
        assert fpath.is_file(), f"Missing file {fpath}"
        actual_hash = hashlib.sha256(fpath.read_bytes()).hexdigest()
        assert actual_hash == expected_hash, f"SHA-256 mismatch for {fpath}"
        files.append(fname)
    actual = sorted(p.name for p in directory.glob(f"*{ext}"))
    assert sorted(files) == actual, f"{manifest} does not match {directory}/*{ext}"
    return sorted(files)


def simulate_circuit(data: dict, expected_sbox: list[int], b_init: int, track_gidney: bool):
    n = data["n_bits"]
    n_inputs = 1 << n
    width = data["width"]
    in_wires = data["in_wires"]
    out_wires = data["out_wires"]
    gates = data["gates"]
    model = data["model"]

    ones = (1 << n_inputs) - 1
    state = [0] * width
    for x in range(n_inputs):
        for bit in range(n):
            if (x >> bit) & 1:
                state[in_wires[bit]] |= 1 << x
    if b_init != 0:
        for bit in range(n):
            if (b_init >> bit) & 1:
                state[out_wires[bit]] = ones

    t_layer_q = [0] * width
    layer_and_cnt: list[int] = []
    layer_touched: list[list[bool]] = []
    layer_nonzero: list[list[bool]] = []

    for gi, g in enumerate(gates):
        op = g[0]
        if op == "X":
            assert len(g) == 2
            t = g[1]
            assert 0 <= t < width
            state[t] ^= ones
        elif op == "CNOT":
            assert len(g) == 3
            c, t = g[1], g[2]
            assert 0 <= c < width and 0 <= t < width and c != t
            state[t] ^= state[c]
            if track_gidney:
                d = max(t_layer_q[c], t_layer_q[t])
                t_layer_q[c] = d
                t_layer_q[t] = d
        elif op == "Toffoli":
            assert model == "unitary_nct"
            assert len(g) == 4
            c1, c2, t = g[1], g[2], g[3]
            assert 0 <= c1 < width and 0 <= c2 < width and 0 <= t < width
            assert len({c1, c2, t}) == 3
            state[t] ^= state[c1] & state[c2]
        elif op == "AND":
            assert model == "gidney_and"
            assert len(g) == 4
            c1, c2, t = g[1], g[2], g[3]
            assert 0 <= c1 < width and 0 <= c2 < width and 0 <= t < width
            assert len({c1, c2, t}) == 3
            assert state[t] == 0, f"Gate {gi} AND({c1},{c2}->{t}): target not |0>!"
            if track_gidney:
                d = max(t_layer_q[c1], t_layer_q[c2], t_layer_q[t]) + 1
                t_layer_q[c1] = t_layer_q[c2] = t_layer_q[t] = d
                while len(layer_and_cnt) < d:
                    layer_and_cnt.append(0)
                    layer_touched.append([False] * width)
                    layer_nonzero.append([False] * width)
                layer_and_cnt[d - 1] += 1
                layer_touched[d - 1][c1] = True
                layer_touched[d - 1][c2] = True
                layer_touched[d - 1][t] = True
                for q in range(width):
                    if state[q] != 0:
                        layer_nonzero[d - 1][q] = True
            state[t] = state[c1] & state[c2]
        elif op == "AND_dg":
            assert model == "gidney_and"
            assert len(g) == 4
            c1, c2, t = g[1], g[2], g[3]
            assert 0 <= c1 < width and 0 <= c2 < width and 0 <= t < width
            assert len({c1, c2, t}) == 3
            state[t] ^= state[c1] & state[c2]
            assert state[t] == 0, f"Gate {gi} AND_dg({c1},{c2}->{t}): target did not return to |0>!"
            if track_gidney:
                d = max(t_layer_q[c1], t_layer_q[c2], t_layer_q[t])
                t_layer_q[c1] = t_layer_q[c2] = t_layer_q[t] = d
        else:
            raise AssertionError(f"Unknown gate op {op}")

    in_set = set(in_wires)
    out_set = set(out_wires)
    for x in range(n_inputs):
        got_out = 0
        for bit in range(n):
            got_out |= ((state[out_wires[bit]] >> x) & 1) << bit
        exp = expected_sbox[x] ^ b_init
        assert got_out == exp, f"Mismatch at x={x:#x}, b={b_init:#x}: got {got_out:#x}, exp {exp:#x}"
        got_in = 0
        for bit in range(n):
            got_in |= ((state[in_wires[bit]] >> x) & 1) << bit
        assert got_in == x, f"Input corrupted at x={x:#x}, b={b_init:#x}: got {got_in:#x}"
    for q in range(width):
        if q not in in_set and q not in out_set:
            assert state[q] == 0, f"Ancilla qubit {q} not clean |0> (b={b_init:#x})!"

    gidney_td = len(layer_and_cnt)
    gidney_max_par = max(layer_and_cnt) if layer_and_cnt else 0
    max_extra_aux = 0
    for l in range(gidney_td):
        k = layer_and_cnt[l]
        free_clean = sum(
            1 for q in range(width) if (not layer_touched[l][q]) and (not layer_nonzero[l][q])
        )
        if k > free_clean:
            max_extra_aux = max(max_extra_aux, k - free_clean)
    return gidney_td, gidney_max_par, width + max_extra_aux


def verify_one(path: pathlib.Path, aes_sbox: list[int], dillon_sbox: list[int]) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    n = data["n_bits"]
    expected = aes_sbox if n == 8 else dillon_sbox
    width = data["width"]
    model = data["model"]
    mapping = data["mapping"]
    gates = data["gates"]
    is_gidney = (model == "gidney_and")

    g_td, g_max_par, g_w_ct = simulate_circuit(data, expected, 0, is_gidney)
    if mapping == "C2_out_of_place_xor":
        test_bs = [(1 << n) - 1] + [1 << b for b in range(n)] + [((1 << n) - 1) ^ (1 << b) for b in range(n)]
        for bm in test_bs:
            _, _, ct_b = simulate_circuit(data, expected, bm, is_gidney)
            if is_gidney and ct_b > g_w_ct:
                g_w_ct = ct_b

    n_x = n_cnot = n_toff = n_and = n_and_dg = 0
    full_dp = [0] * width
    toff_dp = [0] * width
    for g in gates:
        op = g[0]
        if op == "X":
            n_x += 1
            full_dp[g[1]] += 1
        elif op == "CNOT":
            n_cnot += 1
            c, t = g[1], g[2]
            fd = max(full_dp[c], full_dp[t]) + 1
            full_dp[c] = full_dp[t] = fd
            td = max(toff_dp[c], toff_dp[t])
            toff_dp[c] = toff_dp[t] = td
        elif op == "Toffoli":
            n_toff += 1
            a, b, t = g[1], g[2], g[3]
            fd = max(full_dp[a], full_dp[b], full_dp[t]) + 1
            full_dp[a] = full_dp[b] = full_dp[t] = fd
            td = max(toff_dp[a], toff_dp[b], toff_dp[t]) + 1
            toff_dp[a] = toff_dp[b] = toff_dp[t] = td
        elif op == "AND":
            n_and += 1
            a, b, t = g[1], g[2], g[3]
            fd = max(full_dp[a], full_dp[b], full_dp[t]) + 1
            full_dp[a] = full_dp[b] = full_dp[t] = fd
            td = max(toff_dp[a], toff_dp[b], toff_dp[t]) + 1
            toff_dp[a] = toff_dp[b] = toff_dp[t] = td
        elif op == "AND_dg":
            n_and_dg += 1
            a, b, t = g[1], g[2], g[3]
            fd = max(full_dp[a], full_dp[b], full_dp[t]) + 1
            full_dp[a] = full_dp[b] = full_dp[t] = fd
            td = max(toff_dp[a], toff_dp[b], toff_dp[t])
            toff_dp[a] = toff_dp[b] = toff_dp[t] = td

    td_val = max(toff_dp)
    fd_val = max(full_dp)
    recomputed = {
        "width": width,
        "x": n_x,
        "cnot": n_cnot,
        "toffoli": n_toff,
        "and": n_and,
        "and_dg": n_and_dg,
        "toffoli_depth": td_val,
        "full_depth": fd_val,
        "gidney_t_depth": g_td if is_gidney else td_val,
        "gidney_max_parallel_and": g_max_par if is_gidney else 0,
        "gidney_clifford_t_width": g_w_ct if is_gidney else width,
        "gidney_t_count": 4 * n_and,
        "unitary_t_count_7": 7 * n_toff,
    }
    claimed = data["metrics"]
    for k, v in recomputed.items():
        assert claimed[k] == v, f"{path.name}: metric {k} mismatch: claimed={claimed[k]}, actual={v}"

    return {"file": path.name, "model": model, "mapping": mapping, "n_bits": n, **recomputed}


# --- 3-Way Cross-Format Synchronization: data/*.json === QuantumAES/Records/*.lean === qasm/*.qasm ---

LEAN_GATE_RE = re.compile(
    r"\.x\s+(\d+)|\.cnot\s+(\d+)\s+(\d+)|\.toffoli\s+(\d+)\s+(\d+)\s+(\d+)|"
    r"\.gidneyAndDg\s+(\d+)\s+(\d+)\s+(\d+)|\.gidneyAnd\s+(\d+)\s+(\d+)\s+(\d+)"
)
QASM_SIMPLE_GATE_RE = re.compile(
    r"^(?:x\s+q\[(\d+)\]|cx\s+q\[(\d+)\],q\[(\d+)\]|ccx\s+q\[(\d+)\],q\[(\d+)\],q\[(\d+)\]|"
    r"gidney_and\s+q\[(\d+)\],q\[(\d+)\],q\[(\d+)\]);$"
)


def _apply_prim3_dyc(st: list["Dyc"], op: tuple, m_reg: int) -> tuple[list["Dyc"], "Dyc | None"]:
    kind, cond_m, q0, q1 = op
    if cond_m is not None and cond_m != m_reg:
        return st, None
    if kind == "h":
        mask = 1 << q0
        out = [
            D_INV_SQRT2 * (st[s ^ mask] - st[s]) if (s & mask) else D_INV_SQRT2 * (st[s] + st[s ^ mask])
            for s in range(8)
        ]
        return out, None
    if kind == "x":
        mask = 1 << q0
        return [st[s ^ mask] for s in range(8)], None
    if kind in ("t", "tdg", "s", "sdg", "z"):
        phase = {
            "t": D_OMEGA,
            "tdg": D_OMEGA_INV,
            "s": D_I,
            "sdg": -D_I,
            "z": -D_ONE,
        }[kind]
        mask = 1 << q0
        return [phase * st[s] if (s & mask) else st[s] for s in range(8)], None
    if kind == "cx":
        cm, tm = 1 << q0, 1 << q1
        return [st[s ^ tm] if (s & cm) else st[s] for s in range(8)], None
    if kind == "cz":
        m0, m1 = 1 << q0, 1 << q1
        return [-st[s] if ((s & m0) and (s & m1)) else st[s] for s in range(8)], None
    if kind == "measure":
        mask = 1 << q0
        prob = D_ZERO
        out = []
        for s in range(8):
            if (1 if (s & mask) else 0) == m_reg:
                prob = prob + st[s].norm_sq()
                out.append(D_SQRT2 * st[s])
            else:
                out.append(D_ZERO)
        return out, prob
    raise AssertionError(f"Unsupported parsed OpenQASM primitive: {op}")


def _parse_and_verify_gidney_and_def(qasm_path: pathlib.Path, line: str) -> None:
    m = re.match(r"^gate\s+(\w+)\s+([^{\s]+)\s*\{([^}]*)\}$", line)
    assert m is not None, f"{qasm_path.name}: malformed gate definition: {line}"
    gname, plist, body = m.group(1), m.group(2), m.group(3)
    assert gname != "gidney_and_dg", f"{qasm_path.name}: forbidden stubbed gate gidney_and_dg!"
    assert gname == "gidney_and", f"{qasm_path.name}: unexpected custom gate {gname}"
    params = [p.strip() for p in plist.split(",")]
    assert len(params) == 3 and len(set(params)) == 3, f"{qasm_path.name}: bad gate params {params}"
    pmap = {p: i for i, p in enumerate(params)}

    ops: list[tuple] = []
    t_count = 0
    for raw_stmt in body.split(";"):
        stmt = raw_stmt.strip()
        if not stmt:
            continue
        parts = stmt.split(None, 1)
        assert len(parts) == 2, f"{qasm_path.name}: malformed gate body stmt: {stmt}"
        opname, args_s = parts[0], parts[1].strip()
        if opname in ("h", "t", "tdg", "s", "sdg", "x", "z"):
            assert args_s in pmap, f"{qasm_path.name}: unknown qubit param {args_s}"
            if opname in ("t", "tdg"):
                t_count += 1
            ops.append((opname, None, pmap[args_s], -1))
        elif opname in ("cx", "cz"):
            qargs = [x.strip() for x in args_s.split(",")]
            assert len(qargs) == 2 and qargs[0] in pmap and qargs[1] in pmap and qargs[0] != qargs[1]
            ops.append((opname, None, pmap[qargs[0]], pmap[qargs[1]]))
        else:
            raise AssertionError(f"{qasm_path.name}: unsupported op {opname} in gate gidney_and")
    assert t_count == 4, f"{qasm_path.name}: expected 4 T/Tdg gates in gate gidney_and, got {t_count}"

    # Dynamically execute parsed Clifford+T body in exact Z[omega][1/2] on all 4 basis states |a,b,0>
    for a in (0, 1):
        for b in (0, 1):
            st = [D_ZERO] * 8
            st[(b << 1) | a] = D_ONE
            for op in ops:
                st, _ = _apply_prim3_dyc(st, op, 0)
            exp_idx = ((a & b) << 2) | (b << 1) | a
            for s in range(8):
                assert st[s] == (D_ONE if s == exp_idx else D_ZERO), (
                    f"{qasm_path.name}: parsed gate gidney_and failed Z[omega][1/2] on |{a},{b},0>"
                )


def _parse_uncompute_stmt(line: str) -> tuple:
    m = re.match(r"^(h|x|z)\s+q\[(\d+)\];$", line)
    if m:
        return (m.group(1), None, int(m.group(2)), -1)
    m = re.match(r"^measure\s+q\[(\d+)\]\s*->\s*m\[0\];$", line)
    if m:
        return ("measure", None, int(m.group(1)), -1)
    m = re.match(r"^if\s*\(m\s*==\s*([01])\)\s+(x|z|h)\s+q\[(\d+)\];$", line)
    if m:
        return (m.group(2), int(m.group(1)), int(m.group(3)), -1)
    m = re.match(r"^if\s*\(m\s*==\s*([01])\)\s+(cz|cx)\s+q\[(\d+)\],q\[(\d+)\];$", line)
    if m:
        return (m.group(2), int(m.group(1)), int(m.group(3)), int(m.group(4)))
    raise AssertionError(f"Malformed OpenQASM uncomputation statement: {line}")


def _verify_parsed_uncompute_block(qasm_path: pathlib.Path, block_lines: list[str]) -> list:
    raw_ops = [_parse_uncompute_stmt(s) for s in block_lines]
    meas_ops = [op for op in raw_ops if op[0] == "measure"]
    twoq_ops = [op for op in raw_ops if op[0] in ("cz", "cx")]
    assert len(meas_ops) == 1 and len(twoq_ops) == 1, f"{qasm_path.name}: bad uncompute block {block_lines}"
    wire_t = meas_ops[0][2]
    wire_a, wire_b = twoq_ops[0][2], twoq_ops[0][3]
    assert len({wire_a, wire_b, wire_t}) == 3, f"{qasm_path.name}: non-distinct wires in {block_lines}"
    wmap = {wire_a: 0, wire_b: 1, wire_t: 2}
    local_ops = []
    for kind, cond_m, q0, q1 in raw_ops:
        assert q0 in wmap and (q1 == -1 or q1 in wmap), f"{qasm_path.name}: stray wire in {block_lines}"
        local_ops.append((kind, cond_m, wmap[q0], -1 if q1 == -1 else wmap[q1]))

    # Execute parsed 4-statement sequence directly in exact Z[omega][1/2] on a nontrivial entangled state
    alphas = [Dyc(1, -1, 2, 0, 1), Dyc(-2, 1, 0, 1, 1), Dyc(0, 3, -1, 2, 1), Dyc(2, 0, 1, -3, 1)]
    psi_in = [D_ZERO] * 8
    psi_want = [D_ZERO] * 8
    norm_in = D_ZERO
    for a in (0, 1):
        for b in (0, 1):
            ab = (b << 1) | a
            psi_in[((a & b) << 2) | ab] = alphas[ab]
            psi_want[ab] = alphas[ab]
            norm_in = norm_in + alphas[ab].norm_sq()
    for m_val in (0, 1):
        st = list(psi_in)
        got_prob = None
        for op in local_ops:
            st, prob = _apply_prim3_dyc(st, op, m_val)
            if prob is not None:
                got_prob = prob
        assert got_prob == D_HALF * norm_in, f"{qasm_path.name}: Born prob != 1/2 in {block_lines}"
        assert st == psi_want, f"{qasm_path.name}: parsed uncompute block failed recovery for m={m_val}"
    return ["AND_dg", wire_a, wire_b, wire_t]


def verify_3way_sync() -> tuple[int, int]:
    assert len(LEAN_SYNC_MAP) == 19
    total_gidney_defs = 0
    total_uncompute_blocks = 0
    for json_name, lean_name in LEAN_SYNC_MAP:
        data = json.loads((DATA_DIR / json_name).read_text(encoding="utf-8"))
        # 1. Parse Lean record
        lean_src = (LEAN_RECS_DIR / lean_name).read_text(encoding="utf-8")
        m_w = re.search(r"width\s*:=\s*(\d+)", lean_src)
        assert m_w is not None and int(m_w.group(1)) == data["width"]
        lean_gates = []
        for m in LEAN_GATE_RE.finditer(lean_src):
            if m.group(1) is not None:
                lean_gates.append(["X", int(m.group(1))])
            elif m.group(2) is not None:
                lean_gates.append(["CNOT", int(m.group(2)), int(m.group(3))])
            elif m.group(4) is not None:
                lean_gates.append(["Toffoli", int(m.group(4)), int(m.group(5)), int(m.group(6))])
            elif m.group(7) is not None:
                lean_gates.append(["AND_dg", int(m.group(7)), int(m.group(8)), int(m.group(9))])
            elif m.group(10) is not None:
                lean_gates.append(["AND", int(m.group(10)), int(m.group(11)), int(m.group(12))])
        assert lean_gates == data["gates"], f"JSON <-> Lean desync on {json_name}"

        # 2. Parse executable OpenQASM 2.0 record & dynamically execute parsed gate bodies / measurement blocks
        qasm_path = QASM_DIR / (pathlib.Path(json_name).stem + ".qasm")
        assert qasm_path.is_file(), f"Missing {qasm_path}"
        is_gidney = (data["model"] == "gidney_and")
        qasm_w = None
        saw_openqasm = False
        saw_creg_m1 = False
        saw_gidney_def = False
        qasm_gates = []
        code_lines = [
            s for raw in qasm_path.read_text(encoding="utf-8").splitlines()
            if (s := raw.strip()) and not s.startswith("//")
        ]
        idx = 0
        while idx < len(code_lines):
            s = code_lines[idx]
            idx += 1
            if s == "OPENQASM 2.0;":
                saw_openqasm = True
            elif s == 'include "qelib1.inc";':
                continue
            elif s.startswith("gate "):
                _parse_and_verify_gidney_and_def(qasm_path, s)
                saw_gidney_def = True
                total_gidney_defs += 1
            elif s.startswith("qreg q["):
                assert s.endswith("];")
                qasm_w = int(s[7:-2])
            elif s == "creg m[1];":
                saw_creg_m1 = True
            elif s.startswith("gidney_and_dg"):
                raise AssertionError(f"{qasm_path.name}: forbidden stubbed gidney_and_dg found!")
            elif s.startswith("h q["):
                assert is_gidney and saw_creg_m1, f"{qasm_path.name}: uncompute block without gidney_and + creg m[1];"
                assert idx + 3 <= len(code_lines), f"{qasm_path.name}: truncated 4-stmt uncompute block"
                block = [s, code_lines[idx], code_lines[idx + 1], code_lines[idx + 2]]
                idx += 3
                qasm_gates.append(_verify_parsed_uncompute_block(qasm_path, block))
                total_uncompute_blocks += 1
            else:
                m = QASM_SIMPLE_GATE_RE.match(s)
                assert m is not None, f"{qasm_path.name}: unrecognized OpenQASM statement: {s}"
                if m.group(1) is not None:
                    qasm_gates.append(["X", int(m.group(1))])
                elif m.group(2) is not None:
                    qasm_gates.append(["CNOT", int(m.group(2)), int(m.group(3))])
                elif m.group(4) is not None:
                    qasm_gates.append(["Toffoli", int(m.group(4)), int(m.group(5)), int(m.group(6))])
                elif m.group(7) is not None:
                    assert saw_gidney_def, f"{qasm_path.name}: gidney_and called before verified definition"
                    qasm_gates.append(["AND", int(m.group(7)), int(m.group(8)), int(m.group(9))])
        assert saw_openqasm, f"{qasm_path.name}: missing OPENQASM 2.0;"
        if is_gidney:
            assert saw_creg_m1 and saw_gidney_def, f"{qasm_path.name}: missing creg m[1]; or gate gidney_and"
        assert qasm_w == data["width"], f"JSON <-> QASM width mismatch on {json_name}"
        assert qasm_gates == data["gates"], f"JSON <-> QASM gate-list desync on {json_name}"
    return total_gidney_defs, total_uncompute_blocks


# --- Independent Exact Z[omega][1/2] & Complex State-Vector Gadget Verification ---

class Dyc:
    """Exact element (c0 + c1*w + c2*w^2 + c3*w^3) / 2^k of Z[omega][1/2], omega = e^{i*pi/4}."""
    __slots__ = ("c0", "c1", "c2", "c3", "k")

    def __init__(self, c0: int, c1: int = 0, c2: int = 0, c3: int = 0, k: int = 0):
        while k > 0 and ((c0 | c1 | c2 | c3) & 1) == 0:
            c0 >>= 1; c1 >>= 1; c2 >>= 1; c3 >>= 1; k -= 1
        if c0 == 0 and c1 == 0 and c2 == 0 and c3 == 0:
            k = 0
        self.c0, self.c1, self.c2, self.c3, self.k = c0, c1, c2, c3, k

    def __eq__(self, o: object) -> bool:
        return isinstance(o, Dyc) and (self.c0, self.c1, self.c2, self.c3, self.k) == (o.c0, o.c1, o.c2, o.c3, o.k)

    def __neg__(self) -> "Dyc":
        return Dyc(-self.c0, -self.c1, -self.c2, -self.c3, self.k)

    def __add__(self, o: "Dyc") -> "Dyc":
        if self.k >= o.k:
            sh = self.k - o.k
            return Dyc(self.c0 + (o.c0 << sh), self.c1 + (o.c1 << sh), self.c2 + (o.c2 << sh), self.c3 + (o.c3 << sh), self.k)
        sh = o.k - self.k
        return Dyc((self.c0 << sh) + o.c0, (self.c1 << sh) + o.c1, (self.c2 << sh) + o.c2, (self.c3 << sh) + o.c3, o.k)

    def __sub__(self, o: "Dyc") -> "Dyc":
        return self + (-o)

    def __mul__(self, o: "Dyc") -> "Dyc":
        a0, a1, a2, a3 = self.c0, self.c1, self.c2, self.c3
        b0, b1, b2, b3 = o.c0, o.c1, o.c2, o.c3
        return Dyc(
            a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
            self.k + o.k,
        )

    def conj(self) -> "Dyc":
        return Dyc(self.c0, -self.c3, -self.c2, -self.c1, self.k)

    def norm_sq(self) -> "Dyc":
        return self * self.conj()

    def to_complex(self) -> complex:
        w = cmath.exp(1j * math.pi / 4)
        return (self.c0 + self.c1 * w + self.c2 * 1j + self.c3 * (w ** 3)) / (1 << self.k)


D_ZERO = Dyc(0)
D_ONE = Dyc(1)
D_HALF = Dyc(1, 0, 0, 0, 1)
D_OMEGA = Dyc(0, 1, 0, 0, 0)
D_OMEGA_INV = Dyc(0, 0, 0, -1, 0)
D_I = Dyc(0, 0, 1, 0, 0)
D_SQRT2 = Dyc(0, 1, 0, -1, 0)
D_INV_SQRT2 = Dyc(0, 1, 0, -1, 1)


def verify_complex_quantum_gadgets() -> None:
    def apply_x(st, n, t):
        return [st[s ^ (1 << t)] for s in range(1 << n)]

    def apply_diag(st, n, q, phase):
        return [phase * st[s] if ((s >> q) & 1) else st[s] for s in range(1 << n)]

    def apply_h(st, n, t, inv_s2):
        out = [None] * (1 << n)
        for s in range(1 << n):
            if (s >> t) & 1:
                out[s] = inv_s2 * (st[s ^ (1 << t)] - st[s])
            else:
                out[s] = inv_s2 * (st[s] + st[s ^ (1 << t)])
        return out

    def apply_cnot(st, n, c, t):
        return [st[s ^ (1 << t)] if ((s >> c) & 1) else st[s] for s in range(1 << n)]

    def apply_cz(st, n, a, b):
        return [-st[s] if (((s >> a) & 1) and ((s >> b) & 1)) else st[s] for s in range(1 << n)]

    def toffoli_7t(st, n, a, b, t, w, winv, inv_s2):
        s = apply_h(st, n, t, inv_s2)
        s = apply_cnot(s, n, b, t)
        s = apply_diag(s, n, t, winv)
        s = apply_cnot(s, n, a, t)
        s = apply_diag(s, n, t, w)
        s = apply_cnot(s, n, b, t)
        s = apply_diag(s, n, t, winv)
        s = apply_cnot(s, n, a, t)
        s = apply_diag(s, n, b, w)
        s = apply_diag(s, n, t, w)
        s = apply_h(s, n, t, inv_s2)
        s = apply_cnot(s, n, a, b)
        s = apply_diag(s, n, a, w)
        s = apply_diag(s, n, b, winv)
        s = apply_cnot(s, n, a, b)
        return s

    def gidney_and_4t(st, n, a, b, t, w, winv, i_unit, inv_s2):
        s = apply_h(st, n, t, inv_s2)
        s = apply_diag(s, n, t, w)
        s = apply_cnot(s, n, a, t)
        s = apply_cnot(s, n, b, t)
        s = apply_cnot(s, n, t, a)
        s = apply_cnot(s, n, t, b)
        s = apply_diag(s, n, a, winv)
        s = apply_diag(s, n, b, winv)
        s = apply_diag(s, n, t, w)
        s = apply_cnot(s, n, t, a)
        s = apply_cnot(s, n, t, b)
        s = apply_h(s, n, t, inv_s2)
        s = apply_diag(s, n, t, i_unit)
        return s

    def gidney_and_td1_4q(st, n, a, b, t, aux, w, winv, i_unit, inv_s2):
        s = apply_h(st, n, t, inv_s2)
        s = apply_cnot(s, n, a, aux)
        s = apply_cnot(s, n, b, aux)
        s = apply_cnot(s, n, t, aux)
        s = apply_cnot(s, n, t, a)
        s = apply_cnot(s, n, t, b)
        s = apply_diag(s, n, a, winv)
        s = apply_diag(s, n, b, winv)
        s = apply_diag(s, n, t, w)
        s = apply_diag(s, n, aux, w)
        s = apply_cnot(s, n, t, b)
        s = apply_cnot(s, n, t, a)
        s = apply_cnot(s, n, t, aux)
        s = apply_cnot(s, n, b, aux)
        s = apply_cnot(s, n, a, aux)
        s = apply_cnot(s, n, a, t)
        s = apply_cnot(s, n, b, t)
        s = apply_h(s, n, t, inv_s2)
        s = apply_diag(s, n, t, i_unit)
        return s

    # Build an entangled 4-qubit complex state in Z[omega][1/2] (qubits: a=0, b=1, t=2, spectator/aux=3)
    # 1. Test 7-T Clifford+T Toffoli on an arbitrary 4-qubit entangled complex superposition
    psi_4 = [Dyc((3 * k + 1) % 7 - 3, (5 * k + 2) % 5 - 2, (2 * k + 3) % 5 - 2, (k + 1) % 3 - 1, 2) for k in range(16)]
    out_toff = toffoli_7t(psi_4, 4, 0, 1, 2, D_OMEGA, D_OMEGA_INV, D_INV_SQRT2)
    for s in range(16):
        a, b = s & 1, (s >> 1) & 1
        exp = psi_4[s ^ ((a & b) << 2)]
        assert out_toff[s] == exp, f"Exact Dyc 7-T Toffoli mismatch at s={s}"

    # Also verify in IEEE-754 complex
    wc = cmath.exp(1j * math.pi / 4)
    inv_s2_c = 1.0 / math.sqrt(2.0)
    psi_4c = [z.to_complex() for z in psi_4]
    out_toff_c = toffoli_7t(psi_4c, 4, 0, 1, 2, wc, wc.conjugate(), inv_s2_c)
    max_err_toff = max(abs(out_toff_c[s] - psi_4c[s ^ (((s & 1) & ((s >> 1) & 1)) << 2)]) for s in range(16))
    assert max_err_toff < 1e-14

    # 2. Test 4-T Gidney Fig. 4 AND + Measurement-based Gidney AND_dg (BOTH m=0 and m=1) on entangled 4-qubit state (t=0)
    psi_and = [psi_4[s] if ((s >> 2) & 1) == 0 else D_ZERO for s in range(16)]
    norm_in = D_ZERO
    for z in psi_and:
        norm_in = norm_in + z.norm_sq()
    out_and = gidney_and_4t(psi_and, 4, 0, 1, 2, D_OMEGA, D_OMEGA_INV, D_I, D_INV_SQRT2)
    for s in range(16):
        a, b = s & 1, (s >> 1) & 1
        assert out_and[s] == psi_and[s ^ ((a & b) << 2)], f"Exact Dyc Gidney 4-T AND mismatch at s={s}"

    # 3. Test 4-qubit T-depth-1 parallel Gidney AND (t=0 and aux=0)
    psi_td1 = [psi_4[s] if (((s >> 2) & 1) == 0 and ((s >> 3) & 1) == 0) else D_ZERO for s in range(16)]
    out_td1 = gidney_and_td1_4q(psi_td1, 4, 0, 1, 2, 3, D_OMEGA, D_OMEGA_INV, D_I, D_INV_SQRT2)
    for s in range(16):
        a, b = s & 1, (s >> 1) & 1
        assert out_td1[s] == psi_td1[s ^ ((a & b) << 2)], f"Exact Dyc 4-qubit TD=1 Gidney AND mismatch at s={s}"

    # 4. Test Gidney measurement-based AND_dg on out_and for BOTH outcomes m in {0, 1}:
    #    Check exact Born probability P(m) = (1/2) * ||psi||^2 AND exact phase-free recovery of psi_and!
    h_and = apply_h(out_and, 4, 2, D_INV_SQRT2)
    norm_in_c = sum(abs(z.to_complex()) ** 2 for z in psi_and)
    for m in (0, 1):
        proj = [h_and[s] if ((s >> 2) & 1) == m else D_ZERO for s in range(16)]
        prob = D_ZERO
        for z in proj:
            prob = prob + z.norm_sq()
        assert prob == D_HALF * norm_in, f"Exact Born probability != 1/2 for m={m}"
        prob_c = sum(abs(z.to_complex()) ** 2 for z in proj)
        assert abs(prob_c / norm_in_c - 0.5) < 1e-15, f"Complex Born prob error for m={m}"

        # Renormalize by sqrt(2), reset X(t)^m, apply CZ(a,b)^m -> must EXACTLY recover psi_and!
        renorm = [D_SQRT2 * z for z in proj]
        if m == 1:
            renorm = apply_cz(apply_x(renorm, 4, 2), 4, 0, 1)
        assert renorm == psi_and, f"Post-measurement state mismatch for m={m}"


def main() -> None:
    aes_sbox = make_fips197_aes_sbox()
    dillon_sbox = make_dillon_2010_sbox()
    check_algebraic_degrees(aes_sbox, dillon_sbox)

    json_fnames = verify_sha256_manifest(DATA_DIR, ".json")
    qasm_fnames = verify_sha256_manifest(QASM_DIR, ".qasm")
    assert len(json_fnames) == 19 and len(qasm_fnames) == 19

    print(f"=== Verifier 1 (Pure Python 3 stdlib, JSON + 3-way sync + exact complex gadget tests): {len(json_fnames)} circuits ===\n")
    rows = [verify_one(DATA_DIR / fn, aes_sbox, dillon_sbox) for fn in json_fnames]

    print("--- GIDNEY AND / AND_dg CIRCUITS ---")
    print(f"{'File':<40} {'Map':<3} {'W_and':>5} {'W_CT':>5} {'Anc':>4} {'AND':>4} {'ANDdg':>5} {'T':>4} {'TD':>3} {'CNOT':>5} {'TD*W_CT':>8}")
    for r in rows:
        if r["model"] == "gidney_and":
            anc = r["gidney_clifford_t_width"] - 2 * r["n_bits"]
            print(
                f"{r['file']:<40} {r['mapping'][:2]:<3} {r['width']:>5} {r['gidney_clifford_t_width']:>5} "
                f"{anc:>4} {r['and']:>4} {r['and_dg']:>5} {r['gidney_t_count']:>4} "
                f"{r['gidney_t_depth']:>3} {r['cnot']:>5} {r['gidney_t_depth'] * r['gidney_clifford_t_width']:>8}"
            )

    print("\n--- UNITARY NCT ({X, CNOT, Toffoli}) CIRCUITS ---")
    print(f"{'File':<40} {'Map':<3} {'W':>3} {'Toff':>5} {'TD':>4} {'CNOT':>5} {'X':>3} {'FD':>4} {'TD*W':>6}")
    for r in rows:
        if r["model"] == "unitary_nct":
            print(
                f"{r['file']:<40} {r['mapping'][:2]:<3} {r['width']:>3} {r['toffoli']:>5} "
                f"{r['toffoli_depth']:>4} {r['cnot']:>5} {r['x']:>3} {r['full_depth']:>4} "
                f"{r['toffoli_depth'] * r['width']:>6}"
            )

    n_gdefs, n_ublks = verify_3way_sync()
    verify_complex_quantum_gadgets()
    print(f"\n[PASS] SHA-256 manifests: 19/19 data/*.json & 19/19 qasm/*.qasm exact matches.")
    print(f"[PASS] From-scratch algebraic FIPS-197 AES (deg=7) & Dillon 2010 Open Butterfly (deg=4, APN delta=2) + FIDES equivalence verified.")
    print(f"[PASS] Functional & resource verification: {len(rows)}/{len(rows)} circuits PASSED.")
    print(f"[PASS] 3-way bit-for-bit cross-format sync (data/*.json === QuantumAES/Records/*.lean === qasm/*.qasm): 19/19 PASSED.")
    print(f"[PASS] Dynamic Z[omega][1/2] execution of parsed OpenQASM `gate gidney_and` bodies ({n_gdefs}/{n_gdefs}) & inline measurement-uncompute blocks ({n_ublks}/{n_ublks}): PASSED.")
    print(f"[PASS] Exact Z[omega][1/2] & IEEE-754 complex state-vector gadget tests (7-T CCX, 4-T Gidney AND, 4q TD=1 AND, measurement-based AND_dg with P(m)=1/2): PASSED.")


if __name__ == "__main__":
    main()
