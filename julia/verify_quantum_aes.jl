#!/usr/bin/env julia
# Independent Zero-Float Verifier #3 (Pure Julia stdlib, zero external packages, zero floats).
# Run: julia --startup-file=no julia/verify_quantum_aes.jl

const REPO_ROOT = dirname(@__DIR__)
const DATA_DIR = joinpath(REPO_ROOT, "data")

const DILLON_2010 = Int[
     0, 54, 48, 13, 15, 18, 53, 35, 25, 63, 45, 52,  3, 20, 41, 33,
    59, 36,  2, 34, 10,  8, 57, 37, 60, 19, 42, 14, 50, 26, 58, 24,
    39, 27, 21, 17, 16, 29,  1, 62, 47, 40, 51, 56,  7, 43, 44, 38,
    31, 11,  4, 28, 61, 46,  5, 49,  9,  6, 23, 32, 30, 12, 55, 22
]

const FIDES_2013 = Int[
    54,  0, 48, 13, 15, 18, 35, 53, 63, 25, 45, 52,  3, 20, 33, 41,
     8, 10, 57, 37, 59, 36, 34,  2, 26, 50, 58, 24, 60, 19, 14, 42,
    46, 61,  5, 49, 31, 11, 28,  4, 12, 30, 55, 22,  9,  6, 32, 23,
    27, 39, 21, 17, 16, 29, 62,  1, 40, 47, 51, 56,  7, 43, 38, 44
]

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

function verify_dillon_and_fides()
    @assert length(unique(DILLON_2010)) == 64
    for dx in 1:63
        cnt = zeros(Int, 64)
        for x in 0:63
            dy = xor(DILLON_2010[x + 1], DILLON_2010[xor(x, dx) + 1])
            cnt[dy + 1] += 1
            @assert cnt[dy + 1] <= 2
        end
    end
    cols_m = (1, 3, 5, 8, 21, 48)
    for x in 0:63
        ax = 1
        for i in 0:5
            if ((x >> i) & 1) != 0
                ax = xor(ax, cols_m[i + 1])
            end
        end
        @assert DILLON_2010[x + 1] == FIDES_2013[ax + 1]
    end
end

# Minimal pure-stdlib zero-float JSON parser
function parse_json_str(s::String, idx::Int)
    @assert s[idx] == '"'
    i = idx + 1
    buf = IOBuffer()
    while s[i] != '"'
        if s[i] == '\\'
            i += 1
        end
        write(buf, s[i])
        i += 1
    end
    return String(take!(buf)), i + 1
end

function skip_ws(s::String, idx::Int)
    n = lastindex(s)
    while idx <= n && (s[idx] == ' ' || s[idx] == '\n' || s[idx] == '\r' || s[idx] == '\t')
        idx = nextind(s, idx)
    end
    return idx
end

function parse_json_val(s::String, idx::Int)
    idx = skip_ws(s, idx)
    c = s[idx]
    if c == '{'
        d = Dict{String, Any}()
        idx = skip_ws(s, idx + 1)
        if s[idx] == '}'
            return d, idx + 1
        end
        while true
            idx = skip_ws(s, idx)
            k, idx = parse_json_str(s, idx)
            idx = skip_ws(s, idx)
            @assert s[idx] == ':'
            v, idx = parse_json_val(s, idx + 1)
            d[k] = v
            idx = skip_ws(s, idx)
            if s[idx] == ','
                idx += 1
            elseif s[idx] == '}'
                return d, idx + 1
            else
                error("Unexpected char $(s[idx]) in JSON object")
            end
        end
    elseif c == '['
        arr = Any[]
        idx = skip_ws(s, idx + 1)
        if s[idx] == ']'
            return arr, idx + 1
        end
        while true
            v, idx = parse_json_val(s, idx)
            push!(arr, v)
            idx = skip_ws(s, idx)
            if s[idx] == ','
                idx += 1
            elseif s[idx] == ']'
                return arr, idx + 1
            else
                error("Unexpected char $(s[idx]) in JSON array")
            end
        end
    elseif c == '"'
        return parse_json_str(s, idx)
    else
        j = idx
        n = lastindex(s)
        while j <= n && (isdigit(s[j]) || s[j] == '-')
            j += 1
        end
        return parse(Int, s[idx:j-1]), j
    end
end

function simulate_circuit(data::Dict{String, Any}, expected_sbox::Vector{Int}, b_init::Int, is_gidney::Bool)
    n = data["n_bits"]::Int
    n_inputs = 1 << n
    width = data["width"]::Int
    in_wires = Int[w for w in data["in_wires"]]
    out_wires = Int[w for w in data["out_wires"]]
    gates = data["gates"]::Vector{Any}
    model = data["model"]::String

    ones = (BigInt(1) << n_inputs) - BigInt(1)
    state = [BigInt(0) for _ in 1:width]
    for x in 0:(n_inputs - 1)
        for bit in 0:(n - 1)
            if ((x >> bit) & 1) != 0
                state[in_wires[bit + 1] + 1] |= (BigInt(1) << x)
            end
        end
    end
    if b_init != 0
        for bit in 0:(n - 1)
            if ((b_init >> bit) & 1) != 0
                state[out_wires[bit + 1] + 1] = ones
            end
        end
    end

    t_layer_q = zeros(Int, width)
    layer_and_cnt = Int[]
    layer_touched = Vector{Bool}[]
    layer_nonzero = Vector{Bool}[]

    for g in gates
        op = g[1]::String
        if op == "X"
            t = (g[2]::Int) + 1
            @assert 1 <= t <= width
            state[t] = xor(state[t], ones)
        elseif op == "CNOT"
            c = (g[2]::Int) + 1
            t = (g[3]::Int) + 1
            @assert 1 <= c <= width && 1 <= t <= width && c != t
            state[t] = xor(state[t], state[c])
            if is_gidney
                d = max(t_layer_q[c], t_layer_q[t])
                t_layer_q[c] = d
                t_layer_q[t] = d
            end
        elseif op == "Toffoli"
            @assert model == "unitary_nct"
            c1 = (g[2]::Int) + 1
            c2 = (g[3]::Int) + 1
            t  = (g[4]::Int) + 1
            @assert 1 <= c1 <= width && 1 <= c2 <= width && 1 <= t <= width
            @assert c1 != c2 && c1 != t && c2 != t
            state[t] = xor(state[t], state[c1] & state[c2])
        elseif op == "AND"
            @assert model == "gidney_and"
            c1 = (g[2]::Int) + 1
            c2 = (g[3]::Int) + 1
            t  = (g[4]::Int) + 1
            @assert 1 <= c1 <= width && 1 <= c2 <= width && 1 <= t <= width
            @assert c1 != c2 && c1 != t && c2 != t
            @assert state[t] == 0
            d = max(t_layer_q[c1], t_layer_q[c2], t_layer_q[t]) + 1
            t_layer_q[c1] = d
            t_layer_q[c2] = d
            t_layer_q[t] = d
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
        elseif op == "AND_dg"
            @assert model == "gidney_and"
            c1 = (g[2]::Int) + 1
            c2 = (g[3]::Int) + 1
            t  = (g[4]::Int) + 1
            @assert 1 <= c1 <= width && 1 <= c2 <= width && 1 <= t <= width
            @assert c1 != c2 && c1 != t && c2 != t
            state[t] = xor(state[t], state[c1] & state[c2])
            @assert state[t] == 0
            d = max(t_layer_q[c1], t_layer_q[c2], t_layer_q[t])
            t_layer_q[c1] = d
            t_layer_q[c2] = d
            t_layer_q[t] = d
        else
            error("Unknown gate $op")
        end
    end

    in_set = Set(in_wires)
    out_set = Set(out_wires)
    for x in 0:(n_inputs - 1)
        got_out = 0
        got_in = 0
        for bit in 0:(n - 1)
            got_out |= Int((state[out_wires[bit + 1] + 1] >> x) & 1) << bit
            got_in  |= Int((state[in_wires[bit + 1] + 1] >> x) & 1) << bit
        end
        @assert got_out == xor(expected_sbox[x + 1], b_init)
        @assert got_in == x
    end
    for q in 0:(width - 1)
        if !(q in in_set) && !(q in out_set)
            @assert state[q + 1] == 0
        end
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

function verify_file(fname::String, aes_sbox::Vector{Int})
    raw = read(joinpath(DATA_DIR, fname), String)
    data, _ = parse_json_val(raw, 1)
    n = data["n_bits"]::Int
    width = data["width"]::Int
    model = data["model"]::String
    mapping = data["mapping"]::String
    gates = data["gates"]::Vector{Any}
    is_gidney = (model == "gidney_and")
    expected = (n == 8) ? aes_sbox : DILLON_2010

    g_td, g_max_par, g_w_ct = simulate_circuit(data, expected, 0, is_gidney)
    if mapping == "C2_out_of_place_xor"
        all1 = (1 << n) - 1
        test_bs = vcat([all1], [1 << b for b in 0:(n - 1)], [xor(all1, 1 << b) for b in 0:(n - 1)])
        for bm in test_bs
            _, _, ct_b = simulate_circuit(data, expected, bm, is_gidney)
            if is_gidney && ct_b > g_w_ct
                g_w_ct = ct_b
            end
        end
    end

    n_x = n_cnot = n_toff = n_and = n_and_dg = 0
    full_dp = zeros(Int, width)
    toff_dp = zeros(Int, width)
    for g in gates
        op = g[1]::String
        if op == "X"
            n_x += 1
            full_dp[g[2] + 1] += 1
        elseif op == "CNOT"
            n_cnot += 1
            a, b = g[2] + 1, g[3] + 1
            fd = max(full_dp[a], full_dp[b]) + 1
            full_dp[a] = full_dp[b] = fd
            td = max(toff_dp[a], toff_dp[b])
            toff_dp[a] = toff_dp[b] = td
        elseif op == "Toffoli"
            n_toff += 1
            a, b, t = g[2] + 1, g[3] + 1, g[4] + 1
            fd = max(full_dp[a], full_dp[b], full_dp[t]) + 1
            full_dp[a] = full_dp[b] = full_dp[t] = fd
            td = max(toff_dp[a], toff_dp[b], toff_dp[t]) + 1
            toff_dp[a] = toff_dp[b] = toff_dp[t] = td
        elseif op == "AND"
            n_and += 1
            a, b, t = g[2] + 1, g[3] + 1, g[4] + 1
            fd = max(full_dp[a], full_dp[b], full_dp[t]) + 1
            full_dp[a] = full_dp[b] = full_dp[t] = fd
            td = max(toff_dp[a], toff_dp[b], toff_dp[t]) + 1
            toff_dp[a] = toff_dp[b] = toff_dp[t] = td
        elseif op == "AND_dg"
            n_and_dg += 1
            a, b, t = g[2] + 1, g[3] + 1, g[4] + 1
            fd = max(full_dp[a], full_dp[b], full_dp[t]) + 1
            full_dp[a] = full_dp[b] = full_dp[t] = fd
            td = max(toff_dp[a], toff_dp[b], toff_dp[t])
            toff_dp[a] = toff_dp[b] = toff_dp[t] = td
        end
    end

    td_val = maximum(toff_dp)
    fd_val = maximum(full_dp)
    m = data["metrics"]
    @assert m["width"] == width
    @assert m["x"] == n_x
    @assert m["cnot"] == n_cnot
    @assert m["toffoli"] == n_toff
    @assert m["and"] == n_and
    @assert m["and_dg"] == n_and_dg
    @assert m["toffoli_depth"] == td_val
    @assert m["full_depth"] == fd_val
    @assert m["gidney_t_depth"] == (is_gidney ? g_td : td_val)
    @assert m["gidney_max_parallel_and"] == (is_gidney ? g_max_par : 0)
    @assert m["gidney_clifford_t_width"] == (is_gidney ? g_w_ct : width)
    @assert m["gidney_t_count"] == 4 * n_and
    @assert m["unitary_t_count_7"] == 7 * n_toff

    w_eff = is_gidney ? g_w_ct : width
    td_eff = is_gidney ? g_td : td_val
    println("  [OK] $(rpad(fname, 40)) $(mapping[1:2])  W=$(lpad(width, 2))  W_CT=$(lpad(w_eff, 2))  TD=$(lpad(td_eff, 2))  CNOT=$(lpad(n_cnot, 4))  TD*W=$(lpad(td_eff * w_eff, 3))")
end

function main()
    aes_sbox = make_aes_sbox()
    verify_dillon_and_fides()
    files = sort(filter(f -> endswith(f, ".json"), readdir(DATA_DIR)))
    @assert length(files) == 19
    println("=== Verifier 3 (Pure Julia stdlib, zero floats): $(length(files)) circuits ===")
    for fn in files
        verify_file(fn, aes_sbox)
    end
    println("\n[PASS] Julia independent verification: $(length(files))/$(length(files)) quantum circuits PASSED (zero floats).")
    flush(stdout)
end

main()
