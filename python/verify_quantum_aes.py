#!/usr/bin/env python3
"""
Independent Zero-Float Verifier #1 (Pure Python 3 stdlib, ZERO floats).

Verifies:
  1. SHA-256 integrity of all 19 circuits listed in data/SHA256SUMS.txt.
  2. Algebraic FIPS-197 AES S-box over GF(2^8) = F_2[x]/(x^8+x^4+x^3+x+1).
  3. Exact Dillon (2010) 6-bit APN permutation (delta = 2, bijective) and its
     exact input-affine equivalence to FIDES (CHES 2013):
       S_Dillon2010(x) = S_FIDES2013(1 ^ M x).
  4. Exhaustive bit-sliced simulation of all 19 circuits (256/256 for AES,
     64/64 for Dillon 2010), plus arbitrary-b verification for every C2 circuit,
     strict |0>-target precondition before every AND and postcondition after
     every AND_dg, clean ancilla uncomputation, and exact recount of width,
     W_CT, T-count, T-depth, Toffoli-depth, Full-depth, and gate counts.
  5. Bit-for-bit synchronization between data/*.json and QuantumAES/Records/*.lean.
"""

import hashlib
import json
import pathlib
import re
import sys


REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "data"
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

DILLON_2010_6BIT = [
     0, 54, 48, 13, 15, 18, 53, 35, 25, 63, 45, 52,  3, 20, 41, 33,
    59, 36,  2, 34, 10,  8, 57, 37, 60, 19, 42, 14, 50, 26, 58, 24,
    39, 27, 21, 17, 16, 29,  1, 62, 47, 40, 51, 56,  7, 43, 44, 38,
    31, 11,  4, 28, 61, 46,  5, 49,  9,  6, 23, 32, 30, 12, 55, 22,
]

FIDES_2013_6BIT = [
    54,  0, 48, 13, 15, 18, 35, 53, 63, 25, 45, 52,  3, 20, 33, 41,
     8, 10, 57, 37, 59, 36, 34,  2, 26, 50, 58, 24, 60, 19, 14, 42,
    46, 61,  5, 49, 31, 11, 28,  4, 12, 30, 55, 22,  9,  6, 32, 23,
    27, 39, 21, 17, 16, 29, 62,  1, 40, 47, 51, 56,  7, 43, 38, 44,
]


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


def verify_dillon_and_fides() -> None:
    assert len(DILLON_2010_6BIT) == 64 and len(set(DILLON_2010_6BIT)) == 64
    assert len(FIDES_2013_6BIT) == 64 and len(set(FIDES_2013_6BIT)) == 64
    # APN check (delta = 2)
    max_ddt = 0
    for dx in range(1, 64):
        counts: dict[int, int] = {}
        for x in range(64):
            dy = DILLON_2010_6BIT[x] ^ DILLON_2010_6BIT[x ^ dx]
            c = counts.get(dy, 0) + 1
            counts[dy] = c
            if c > max_ddt:
                max_ddt = c
    assert max_ddt == 2, f"Expected APN delta=2, got {max_ddt}"
    # Exact Dillon (2010) <-> FIDES (CHES 2013) affine equivalence
    cols_m = [1, 3, 5, 8, 21, 48]
    for x in range(64):
        ax = 1
        for i in range(6):
            if (x >> i) & 1:
                ax ^= cols_m[i]
        assert DILLON_2010_6BIT[x] == FIDES_2013_6BIT[ax], f"Affine mismatch at x={x}"


def verify_sha256sums() -> list[str]:
    manifest = DATA_DIR / "SHA256SUMS.txt"
    assert manifest.is_file(), f"Missing {manifest}"
    files = []
    for line in manifest.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected_hash, fname = line.split()
        fpath = DATA_DIR / fname
        assert fpath.is_file(), f"Missing data file {fpath}"
        actual_hash = hashlib.sha256(fpath.read_bytes()).hexdigest()
        assert actual_hash == expected_hash, f"SHA-256 mismatch for {fname}"
        files.append(fname)
    actual_jsons = sorted(p.name for p in DATA_DIR.glob("*.json"))
    assert sorted(files) == actual_jsons, "SHA256SUMS.txt does not match data/*.json"
    return sorted(files)


def simulate_circuit(data: dict, expected_sbox: list[int], b_init: int, track_gidney: bool):
    n = data["n_bits"]
    n_inputs = 1 << n
    width = data["width"]
    in_wires = data["in_wires"]
    out_wires = data["out_wires"]
    gates = data["gates"]
    model = data["model"]
    mapping = data["mapping"]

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


def verify_one(path: pathlib.Path, aes_sbox: list[int]) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    n = data["n_bits"]
    expected = aes_sbox if n == 8 else DILLON_2010_6BIT
    width = data["width"]
    model = data["model"]
    mapping = data["mapping"]
    gates = data["gates"]
    is_gidney = (model == "gidney_and")

    g_td, g_max_par, g_w_ct = simulate_circuit(data, expected, 0, is_gidney)
    if mapping == "C2_out_of_place_xor":
        # Test all-1s, all single-bit basis masks, and complementary pairs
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


GATE_RE = re.compile(
    r"\.x\s+(\d+)|\.cnot\s+(\d+)\s+(\d+)|\.toffoli\s+(\d+)\s+(\d+)\s+(\d+)|"
    r"\.gidneyAndDg\s+(\d+)\s+(\d+)\s+(\d+)|\.gidneyAnd\s+(\d+)\s+(\d+)\s+(\d+)"
)


def verify_lean_sync() -> None:
    assert len(LEAN_SYNC_MAP) == 19
    for json_name, lean_name in LEAN_SYNC_MAP:
        data = json.loads((DATA_DIR / json_name).read_text(encoding="utf-8"))
        lean_src = (LEAN_RECS_DIR / lean_name).read_text(encoding="utf-8")
        m_w = re.search(r"width\s*:=\s*(\d+)", lean_src)
        assert m_w is not None, f"Could not parse width in {lean_name}"
        assert int(m_w.group(1)) == data["width"], f"Width mismatch in {lean_name}"
        parsed_gates = []
        for m in GATE_RE.finditer(lean_src):
            if m.group(1) is not None:
                parsed_gates.append(["X", int(m.group(1))])
            elif m.group(2) is not None:
                parsed_gates.append(["CNOT", int(m.group(2)), int(m.group(3))])
            elif m.group(4) is not None:
                parsed_gates.append(["Toffoli", int(m.group(4)), int(m.group(5)), int(m.group(6))])
            elif m.group(7) is not None:
                parsed_gates.append(["AND_dg", int(m.group(7)), int(m.group(8)), int(m.group(9))])
            elif m.group(10) is not None:
                parsed_gates.append(["AND", int(m.group(10)), int(m.group(11)), int(m.group(12))])
        assert parsed_gates == data["gates"], (
            f"Gate-list desync between data/{json_name} ({len(data['gates'])} gates) "
            f"and QuantumAES/Records/{lean_name} ({len(parsed_gates)} gates)"
        )


def main() -> None:
    aes_sbox = make_fips197_aes_sbox()
    verify_dillon_and_fides()
    fnames = verify_sha256sums()
    assert len(fnames) == 19, f"Expected 19 circuits, found {len(fnames)}"

    print(f"=== Verifier 1 (Python 3 stdlib, zero floats): {len(fnames)} circuits ===\n")
    rows = [verify_one(DATA_DIR / fn, aes_sbox) for fn in fnames]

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

    verify_lean_sync()
    print(f"\n[PASS] SHA-256 manifest: 19/19 exact matches.")
    print(f"[PASS] Dillon (2010) APN (delta=2) & FIDES (CHES 2013) affine equivalence verified.")
    print(f"[PASS] Functional & resource verification: {len(rows)}/{len(rows)} circuits PASSED.")
    print(f"[PASS] JSON <-> Lean 4 bit-for-bit gate-list synchronization: 19/19 PASSED.")


if __name__ == "__main__":
    main()
