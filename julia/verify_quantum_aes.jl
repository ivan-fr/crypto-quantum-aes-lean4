#!/usr/bin/env julia
# Independent Decoupled Zero-Float Verifier #3 (Pure Julia stdlib, zero external packages, zero floats).
# DECOUPLED INPUT FORMAT: Parses QuantumAES/Records/*.lean DIRECTLY (zero reads from data/*.json!).
# Independently derives BOTH FIPS-197 AES (over GF(2^8)) and Dillon (2010) (via the GF(2^3) Open
# Butterfly algebraic construction, zero hardcoded lookup table!) from scratch.
# Run: julia --startup-file=no julia/verify_quantum_aes.jl

const REPO_ROOT = dirname(@__DIR__)
const LEAN_RECS_DIR = joinpath(REPO_ROOT, "QuantumAES", "Records")

# --- Algebraic Standard 1: FIPS-197 AES S-Box over GF(2^8) = F_2[x]/(x^8+x^4+x^3+x+1) ---

function gf256_mul(a::Int, b::Int)::Int
    r = 0
    for _ in 1:8
        if (b & 1) != 0
            r = xor(r, a)
        end
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi != 0
            a = xor(a, 0x1B)
        end
        b >>= 1
    end
    return r
end

function gf256_inv(a::Int)::Int
    a == 0 && return 0
    r = 1
    base = a
    e = 254
    while e > 0
        if (e & 1) != 0
            r = gf256_mul(r, base)
        end
        base = gf256_mul(base, base)
        e >>= 1
    end
    @assert gf256_mul(a, r) == 1
    return r
end

function make_aes_sbox()::Vector{Int}
    sb = Vector{Int}(undef, 256)
    for x in 0:255
        inv = gf256_inv(x)
        y = 0
        for i in 0:7
            bit = xor(
                (inv >> i),
                (inv >> ((i + 4) % 8)),
                (inv >> ((i + 5) % 8)),
                (inv >> ((i + 6) % 8)),
                (inv >> ((i + 7) % 8))
            ) & 1
            y |= bit << i
        end
        sb[x + 1] = xor(y, 0x63)
    end
    @assert sb[1] == 0x63 && sb[2] == 0x7c && sb[256] == 0x16
    @assert length(unique(sb)) == 256
    return sb
end

# --- Algebraic Standard 2: Dillon (2010) 6-Bit APN via GF(2^3) Open Butterfly (zero lookup table) ---

function gf8_mul(a::Int, b::Int)::Int
    r = 0
    for _ in 1:3
        if (b & 1) != 0
            r = xor(r, a)
        end
        hi = a & 4
        a = (a << 1) & 7
        if hi != 0
            a = xor(a, 3) # t^3 + t + 1
        end
        b >>= 1
    end
    return r
end

function gf8_pow(a::Int, e::Int)::Int
    r = 1
    for _ in 1:e
        r = gf8_mul(r, a)
    end
    return r
end

function apply_mat6(cols::NTuple{6, Int}, x::Int)::Int
    r = 0
    for i in 0:5
        if ((x >> i) & 1) != 0
            r = xor(r, cols[i + 1])
        end
    end
    return r
end

function make_dillon_2010_sbox()::Vector{Int}
    # Perrin-Udovenko-Biryukov (CRYPTO 2016) Open Butterfly over GF(2^3) = F_2[t]/(t^3+t+1):
    #   u = (x ^ y^3)^5 ^ (t * y),  v = (y ^ t * u)^3 ^ u^3
    # Conjugated by exact affine equivalence (L_in, c_in=9, c_out=42, L_out) to Dillon (2010) (0 -> 0).
    l_in  = (34, 8, 60, 6, 4, 5)
    l_out = (53, 14, 45, 43, 1, 33)
    sb = Vector{Int}(undef, 64)
    for z in 0:63
        xy = xor(apply_mat6(l_in, z), 9)
        x = xy & 7
        y = (xy >> 3) & 7
        u = xor(gf8_pow(xor(x, gf8_pow(y, 3)), 5), gf8_mul(2, y))
        v = xor(gf8_pow(xor(y, gf8_mul(2, u)), 3), gf8_pow(u, 3))
        sb[z + 1] = apply_mat6(l_out, xor(u | (v << 3), 42))
    end
    @assert sb[1] == 0 && sb[2] == 54 && sb[64] == 22
    @assert length(unique(sb)) == 64
    # Verify APN differential uniformity (delta = 2)
    for dx in 1:63
        cnt = zeros(Int, 64)
        for x in 0:63
            dy = xor(sb[x + 1], sb[xor(x, dx) + 1])
            cnt[dy + 1] += 1
            @assert cnt[dy + 1] <= 2
        end
    end
    return sb
end

# --- Direct Lean 4 Record Parser (zero JSON reads!) ---

struct LeanGate
    op::Symbol
    a::Int
    b::Int
    c::Int
end

function parse_lean_record(path::String)
    src = read(path, String)
    m_w = match(r"width\s*:=\s*(\d+)", src)
    @assert m_w !== nothing "Cannot find width in $path"
    width = parse(Int, m_w.captures[1])

    is_gidney = occursin("isGidneyAnd = true", src)
    is_nct = occursin("isUnitaryNCT = true", src)
    @assert is_gidney ⊻ is_nct "Ambiguous gate model in $path"

    is_dillon = occursin("verifyDillonC", src)
    n_bits = is_dillon ? 6 : 8
    is_c2 = occursin("verifyAesC2_sound", src) || occursin("verifyDillonC2_sound", src)

    gates = LeanGate[]
    gate_re = r"\.x\s+(\d+)|\.cnot\s+(\d+)\s+(\d+)|\.toffoli\s+(\d+)\s+(\d+)\s+(\d+)|\.gidneyAndDg\s+(\d+)\s+(\d+)\s+(\d+)|\.gidneyAnd\s+(\d+)\s+(\d+)\s+(\d+)"
    for m in eachmatch(gate_re, src)
        if m.captures[1] !== nothing
            push!(gates, LeanGate(:X, parse(Int, m.captures[1]), -1, -1))
        elseif m.captures[2] !== nothing
            push!(gates, LeanGate(:CNOT, parse(Int, m.captures[2]), parse(Int, m.captures[3]), -1))
        elseif m.captures[4] !== nothing
            push!(gates, LeanGate(:Toffoli, parse(Int, m.captures[4]), parse(Int, m.captures[5]), parse(Int, m.captures[6])))
        elseif m.captures[7] !== nothing
            push!(gates, LeanGate(:AND_dg, parse(Int, m.captures[7]), parse(Int, m.captures[8]), parse(Int, m.captures[9])))
        elseif m.captures[10] !== nothing
            push!(gates, LeanGate(:AND, parse(Int, m.captures[10]), parse(Int, m.captures[11]), parse(Int, m.captures[12])))
        end
    end
    @assert !isempty(gates) "No gates parsed from $path"

    # Extract claimed metrics directly from the Lean metrics theorem
    function grab(rx::Regex)
        mm = match(rx, src)
        return mm === nothing ? -1 : parse(Int, mm.captures[1])
    end
    claimed = Dict{String, Int}(
        "width" => grab(r"\.width\s*=\s*(\d+)"),
        "x" => grab(r"\.countX\s*=\s*(\d+)"),
        "cnot" => grab(r"\.countCNOT\s*=\s*(\d+)"),
        "toffoli" => grab(r"\.countToffoli\s*=\s*(\d+)"),
        "and" => grab(r"\.countAnd\s*=\s*(\d+)"),
        "and_dg" => grab(r"\.countAndDg\s*=\s*(\d+)"),
        "td" => grab(r"\.toffoliDepth\s*=\s*(\d+)"),
        "fd" => grab(r"\.fullDepth\s*=\s*(\d+)"),
    )
    if is_gidney
        mg = match(r"GidneyMetrics\s+\S+\s+(?:true|false)\s*=\s*\((\d+),\s*(\d+),\s*(\d+)\)", src)
        @assert mg !== nothing "Missing GidneyMetrics claim in $path"
        claimed["g_td"] = parse(Int, mg.captures[1])
        claimed["g_par"] = parse(Int, mg.captures[2])
        claimed["w_ct"] = parse(Int, mg.captures[3])
    end

    return (width=width, n_bits=n_bits, is_gidney=is_gidney, is_c2=is_c2, gates=gates, claimed=claimed)
end

function simulate_circuit(n::Int, width::Int, is_gidney::Bool, gates::Vector{LeanGate},
                          expected_sbox::Vector{Int}, b_init::Int)
    n_inputs = 1 << n
    ones = (BigInt(1) << n_inputs) - BigInt(1)
    state = [BigInt(0) for _ in 1:width]
    for x in 0:(n_inputs - 1)
        for bit in 0:(n - 1)
            if ((x >> bit) & 1) != 0
                state[bit + 1] |= (BigInt(1) << x)
            end
        end
    end
    if b_init != 0
        for bit in 0:(n - 1)
            if ((b_init >> bit) & 1) != 0
                state[n + bit + 1] = ones
            end
        end
    end

    t_layer_q = zeros(Int, width)
    layer_and_cnt = Int[]
    layer_touched = Vector{Bool}[]
    layer_nonzero = Vector{Bool}[]

    for g in gates
        if g.op === :X
            t = g.a + 1
            @assert 1 <= t <= width
            state[t] = xor(state[t], ones)
        elseif g.op === :CNOT
            c = g.a + 1; t = g.b + 1
            @assert 1 <= c <= width && 1 <= t <= width && c != t
            state[t] = xor(state[t], state[c])
            if is_gidney
                d = max(t_layer_q[c], t_layer_q[t])
                t_layer_q[c] = d; t_layer_q[t] = d
            end
        elseif g.op === :Toffoli
            @assert !is_gidney
            c1 = g.a + 1; c2 = g.b + 1; t = g.c + 1
            @assert 1 <= c1 <= width && 1 <= c2 <= width && 1 <= t <= width
            @assert c1 != c2 && c1 != t && c2 != t
            state[t] = xor(state[t], state[c1] & state[c2])
        elseif g.op === :AND
            @assert is_gidney
            c1 = g.a + 1; c2 = g.b + 1; t = g.c + 1
            @assert 1 <= c1 <= width && 1 <= c2 <= width && 1 <= t <= width
            @assert c1 != c2 && c1 != t && c2 != t
            @assert state[t] == 0
            d = max(t_layer_q[c1], t_layer_q[c2], t_layer_q[t]) + 1
            t_layer_q[c1] = d; t_layer_q[c2] = d; t_layer_q[t] = d
            while length(layer_and_cnt) < d
                push!(layer_and_cnt, 0)
                push!(layer_touched, falses(width))
                push!(layer_nonzero, falses(width))
            end
            layer_and_cnt[d] += 1
            layer_touched[d][c1] = true
            layer_touched[d][c2] = true
            layer_touched[d][t] = true
            for q in 1:width
                if state[q] != 0
                    layer_nonzero[d][q] = true
                end
            end
            state[t] = state[c1] & state[c2]
        elseif g.op === :AND_dg
            @assert is_gidney
            c1 = g.a + 1; c2 = g.b + 1; t = g.c + 1
            @assert 1 <= c1 <= width && 1 <= c2 <= width && 1 <= t <= width
            @assert c1 != c2 && c1 != t && c2 != t
            state[t] = xor(state[t], state[c1] & state[c2])
            @assert state[t] == 0
            d = max(t_layer_q[c1], t_layer_q[c2], t_layer_q[t])
            t_layer_q[c1] = d; t_layer_q[c2] = d; t_layer_q[t] = d
        end
    end

    for x in 0:(n_inputs - 1)
        got_out = 0; got_in = 0
        for bit in 0:(n - 1)
            got_out |= Int((state[n + bit + 1] >> x) & 1) << bit
            got_in  |= Int((state[bit + 1] >> x) & 1) << bit
        end
        @assert got_out == xor(expected_sbox[x + 1], b_init)
        @assert got_in == x
    end
    for q in (2 * n):(width - 1)
        @assert state[q + 1] == 0
    end

    g_td = length(layer_and_cnt)
    g_max_par = isempty(layer_and_cnt) ? 0 : maximum(layer_and_cnt)
    max_extra = 0
    for l in 1:g_td
        k = layer_and_cnt[l]
        fc = count(q -> !layer_touched[l][q] && !layer_nonzero[l][q], 1:width)
        if k > fc
            max_extra = max(max_extra, k - fc)
        end
    end
    return g_td, g_max_par, width + max_extra
end

function verify_lean_file(fname::String, aes_sbox::Vector{Int}, dillon_sbox::Vector{Int})
    rec = parse_lean_record(joinpath(LEAN_RECS_DIR, fname))
    expected = (rec.n_bits == 8) ? aes_sbox : dillon_sbox

    g_td, g_max_par, g_w_ct = simulate_circuit(rec.n_bits, rec.width, rec.is_gidney, rec.gates, expected, 0)
    if rec.is_c2
        all1 = (1 << rec.n_bits) - 1
        test_bs = vcat([all1], [1 << b for b in 0:(rec.n_bits - 1)], [xor(all1, 1 << b) for b in 0:(rec.n_bits - 1)])
        for bm in test_bs
            _, _, ct_b = simulate_circuit(rec.n_bits, rec.width, rec.is_gidney, rec.gates, expected, bm)
            if rec.is_gidney && ct_b > g_w_ct
                g_w_ct = ct_b
            end
        end
    end

    n_x = n_cnot = n_toff = n_and = n_and_dg = 0
    full_dp = zeros(Int, rec.width)
    toff_dp = zeros(Int, rec.width)
    for g in rec.gates
        if g.op === :X
            n_x += 1; full_dp[g.a + 1] += 1
        elseif g.op === :CNOT
            n_cnot += 1
            a, b = g.a + 1, g.b + 1
            fd = max(full_dp[a], full_dp[b]) + 1; full_dp[a] = full_dp[b] = fd
            td = max(toff_dp[a], toff_dp[b]);     toff_dp[a] = toff_dp[b] = td
        elseif g.op === :Toffoli || g.op === :AND
            if g.op === :Toffoli; n_toff += 1; else; n_and += 1; end
            a, b, t = g.a + 1, g.b + 1, g.c + 1
            fd = max(full_dp[a], full_dp[b], full_dp[t]) + 1; full_dp[a] = full_dp[b] = full_dp[t] = fd
            td = max(toff_dp[a], toff_dp[b], toff_dp[t]) + 1; toff_dp[a] = toff_dp[b] = toff_dp[t] = td
        elseif g.op === :AND_dg
            n_and_dg += 1
            a, b, t = g.a + 1, g.b + 1, g.c + 1
            fd = max(full_dp[a], full_dp[b], full_dp[t]) + 1; full_dp[a] = full_dp[b] = full_dp[t] = fd
            td = max(toff_dp[a], toff_dp[b], toff_dp[t]);     toff_dp[a] = toff_dp[b] = toff_dp[t] = td
        end
    end

    td_val = maximum(toff_dp)
    fd_val = maximum(full_dp)
    c = rec.claimed
    @assert c["width"] == rec.width
    @assert c["x"] == n_x
    @assert c["cnot"] == n_cnot
    @assert c["toffoli"] == n_toff
    @assert c["and"] == n_and
    @assert c["and_dg"] == n_and_dg
    @assert c["td"] == td_val
    @assert c["fd"] == fd_val
    if rec.is_gidney
        @assert c["g_td"] == g_td
        @assert c["g_par"] == g_max_par
        @assert c["w_ct"] == g_w_ct
    end

    w_eff = rec.is_gidney ? g_w_ct : rec.width
    td_eff = rec.is_gidney ? g_td : td_val
    map_tag = rec.is_c2 ? "C2" : "C1"
    println("  [OK] $(rpad(fname, 34)) $(map_tag)  W=$(lpad(rec.width, 2))  W_CT=$(lpad(w_eff, 2))  TD=$(lpad(td_eff, 2))  CNOT=$(lpad(n_cnot, 4))  TD*W=$(lpad(td_eff * w_eff, 3))")
end

function main()
    aes_sbox = make_aes_sbox()
    dillon_sbox = make_dillon_2010_sbox()
    files = sort(filter(f -> endswith(f, ".lean"), readdir(LEAN_RECS_DIR)))
    @assert length(files) == 19
    println("=== Verifier 3 (Pure Julia stdlib, DECOUPLED: parses QuantumAES/Records/*.lean directly, zero JSON): $(length(files)) circuits ===")
    for fn in files
        verify_lean_file(fn, aes_sbox, dillon_sbox)
    end
    println("\n[PASS] Algebraic FIPS-197 AES (GF(2^8)) & Dillon 2010 Open Butterfly (GF(2^3), APN delta=2) derived from scratch.")
    println("[PASS] Julia decoupled .lean verification: $(length(files))/$(length(files)) quantum circuits PASSED (zero JSON, zero floats).")
    flush(stdout)
end

main()
