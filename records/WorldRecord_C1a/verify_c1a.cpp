#include <bits/stdc++.h>
using namespace std;

// Exact 3-prime 60-bit NTT + 192-bit Garner CRT verifier for C1a step functions.
// Primes p_i = k_i * 2^25 + 1 < 2^60, so product > 2^177 (max conv entry < 2^110).
using u64 = uint64_t;
using u128 = __uint128_t;

static constexpr u64 MODS[3] = {
    1152921504606584833ULL, // 34359738367 * 2^25 + 1? Wait: let's verify primality and primitive root!
    1152921504598720513ULL,
    1152921504581943297ULL
};

u64 mul_mod(u64 a, u64 b, u64 m) {
    return (u64)((u128)a * b % m);
}

u64 pow_mod(u64 a, u64 e, u64 m) {
    u64 r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = mul_mod(r, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return r;
}

bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n % p == 0) return n == p;
    }
    u64 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (u64 a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        u64 x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; r++) {
            x = mul_mod(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

u64 find_primitive_root(u64 p) {
    u64 phi = p - 1;
    vector<u64> fac;
    u64 x = phi;
    for (u64 d = 2; d * d <= x; d++) {
        if (x % d == 0) {
            fac.push_back(d);
            while (x % d == 0) x /= d;
        }
        if (d > 1000000 && x > 1) {
            // fallback: check if x is prime
            if (is_prime_u64(x)) { fac.push_back(x); x = 1; break; }
        }
    }
    if (x > 1) fac.push_back(x);
    for (u64 g = 2; g < p; g++) {
        bool ok = true;
        for (u64 q : fac) {
            if (pow_mod(g, phi / q, p) == 1) { ok = false; break; }
        }
        if (ok) return g;
    }
    return 0;
}

void ntt(vector<u64>& a, bool inv, u64 mod, u64 root) {
    size_t n = a.size();
    for (size_t i = 1, j = 0; i < n; i++) {
        size_t bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) swap(a[i], a[j]);
    }
    for (size_t len = 2; len <= n; len <<= 1) {
        u64 wlen = pow_mod(root, (mod - 1) / len, mod);
        if (inv) wlen = pow_mod(wlen, mod - 2, mod);
        size_t half = len >> 1;
        vector<u64> w(half);
        w[0] = 1;
        for (size_t j = 1; j < half; j++) w[j] = mul_mod(w[j - 1], wlen, mod);
        #pragma omp parallel for schedule(static) if (n >= 65536)
        for (size_t i = 0; i < n; i += len) {
            for (size_t j = 0; j < half; j++) {
                u64 u = a[i + j];
                u64 v = mul_mod(a[i + j + half], w[j], mod);
                u64 s = u + v;
                if (s >= mod) s -= mod;
                u64 d = (u >= v) ? (u - v) : (u + mod - v);
                a[i + j] = s;
                a[i + j + half] = d;
            }
        }
    }
    if (inv) {
        u64 n_inv = pow_mod(n, mod - 2, mod);
        #pragma omp parallel for schedule(static) if (n >= 65536)
        for (size_t i = 0; i < n; i++) a[i] = mul_mod(a[i], n_inv, mod);
    }
}

struct u192 {
    u64 lo, mid, hi;
    bool operator>(const u192& o) const {
        if (hi != o.hi) return hi > o.hi;
        if (mid != o.mid) return mid > o.mid;
        return lo > o.lo;
    }
    bool operator==(const u192& o) const {
        return hi == o.hi && mid == o.mid && lo == o.lo;
    }
};

static u192 add192(u192 a, u128 b) {
    u128 s0 = (u128)a.lo + (u64)b;
    u128 s1 = (u128)a.mid + (u64)(b >> 64) + (u64)(s0 >> 64);
    u64 s2 = a.hi + (u64)(s1 >> 64);
    return {(u64)s0, (u64)s1, s2};
}

static u192 mul128_64(u128 a, u64 b) {
    u64 a0 = (u64)a, a1 = (u64)(a >> 64);
    u128 p0 = (u128)a0 * b;
    u128 p1 = (u128)a1 * b + (p0 >> 64);
    return {(u64)p0, (u64)p1, (u64)(p1 >> 64)};
}

static u192 add192_192(u192 a, u192 b) {
    u128 s0 = (u128)a.lo + b.lo;
    u128 s1 = (u128)a.mid + b.mid + (s0 >> 64);
    u64 s2 = a.hi + b.hi + (u64)(s1 >> 64);
    return {(u64)s0, (u64)s1, s2};
}

static string to_dec(u192 x) {
    if (x.lo == 0 && x.mid == 0 && x.hi == 0) return "0";
    string s;
    while (x.lo || x.mid || x.hi) {
        u128 rem = 0;
        u64 parts[3] = {x.hi, x.mid, x.lo};
        u64 out[3] = {0, 0, 0};
        for (int i = 0; i < 3; i++) {
            u128 cur = (rem << 64) | parts[i];
            out[i] = (u64)(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        }
        x.hi = out[0]; x.mid = out[1]; x.lo = out[2];
        string chunk = to_string((u64)rem);
        if (x.lo || x.mid || x.hi) {
            chunk = string(9 - chunk.size(), '0') + chunk;
        }
        s = chunk + s;
    }
    return s;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        cerr << "Usage: " << argv[0] << " <file.i64le>\n";
        return 1;
    }
    // Find 3 primes of form k * 2^25 + 1 near 2^60 - 1
    vector<u64> mods, roots;
    for (u64 k = (1ULL << 34) - 1; mods.size() < 3; k--) {
        u64 p = (k << 25) + 1;
        if (is_prime_u64(p)) {
            mods.push_back(p);
            roots.push_back(find_primitive_root(p));
        }
    }

    ifstream fin(argv[1], ios::binary);
    if (!fin) { cerr << "Cannot open " << argv[1] << "\n"; return 1; }
    fin.seekg(0, ios::end);
    size_t bytes = fin.tellg();
    fin.seekg(0, ios::beg);
    if (bytes == 0 || bytes % 8 != 0) { cerr << "Invalid byte size " << bytes << "\n"; return 1; }
    size_t N = bytes / 8;
    vector<int64_t> a_signed(N);
    if (!fin.read(reinterpret_cast<char*>(a_signed.data()), bytes)) { cerr << "Read failed\n"; return 1; }
    u128 S = 0;
    uint64_t max_a = 0;
    size_t n_zeros = 0;
    for (size_t i = 0; i < N; i++) {
        if (a_signed[i] < 0) { cerr << "Negative height at " << i << "\n"; return 2; }
        S += (u64)a_signed[i];
        max_a = max(max_a, (u64)a_signed[i]);
        if (a_signed[i] == 0) n_zeros++;
    }

    size_t sz = 1;
    while (sz < 2 * N) sz <<= 1;
    vector<vector<u64>> conv(3, vector<u64>(sz, 0));
    for (int m = 0; m < 3; m++) {
        u64 mod = mods[m], root = roots[m];
        auto& buf = conv[m];
        for (size_t i = 0; i < N; i++) buf[i] = (u64)a_signed[i] % mod;
        ntt(buf, false, mod, root);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < sz; i++) buf[i] = mul_mod(buf[i], buf[i], mod);
        ntt(buf, true, mod, root);
    }

    u64 p0 = mods[0], p1 = mods[1], p2 = mods[2];
    u64 inv_p0_p1 = pow_mod(p0 % p1, p1 - 2, p1);
    u64 p0p1_mod_p2 = mul_mod(p0 % p2, p1 % p2, p2);
    u64 inv_p0p1_p2 = pow_mod(p0p1_mod_p2, p2 - 2, p2);
    u128 p0p1 = (u128)p0 * p1;

    u192 max_val = {0, 0, 0};
    size_t max_k = 0;
    for (size_t k = 0; k < 2 * N - 1; k++) {
        u64 r0 = conv[0][k], r1 = conv[1][k], r2 = conv[2][k];
        u64 t1 = mul_mod((r1 + p1 - (r0 % p1)) % p1, inv_p0_p1, p1);
        u128 x01 = (u128)r0 + (u128)t1 * p0;
        u64 x01_mod_p2 = (u64)(x01 % p2);
        u64 t2 = mul_mod((r2 + p2 - x01_mod_p2) % p2, inv_p0p1_p2, p2);
        u192 val = add192_192(add192({0,0,0}, x01), mul128_64(p0p1, t2));
        if (val > max_val) {
            max_val = val;
            max_k = k;
        }
    }

    // Direct O(N) recomputation at max_k
    u192 direct = {0, 0, 0};
    size_t i_lo = (max_k >= N) ? (max_k - (N - 1)) : 0;
    size_t i_hi = min(max_k, N - 1);
    for (size_t i = i_lo; i <= i_hi; i++) {
        size_t j = max_k - i;
        u128 prod = (u128)(u64)a_signed[i] * (u64)a_signed[j];
        direct = add192(direct, prod);
    }
    if (!(direct == max_val)) {
        cerr << "MISMATCH between NTT and direct sum!\n";
        return 3;
    }

    cout << "N=" << N << " zeros=" << n_zeros << " max_a=" << max_a << "\n";
    cout << "S=" << to_dec(add192({0,0,0}, S)) << "\n";
    cout << "max_k=" << max_k << "\n";
    cout << "M=" << to_dec(max_val) << "\n";
    return 0;
}
