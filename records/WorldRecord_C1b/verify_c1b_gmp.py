import ctypes, gzip, os, sys, time
import numpy as np
from fractions import Fraction

# Independent zero-float Kronecker big-int verifier calling libgmp.so.10 directly.
# Shares zero code with verify_c1b.cpp.
gmp = ctypes.CDLL("libgmp.so.10")

class mpz_t(ctypes.Structure):
    _fields_ = [("_mp_alloc", ctypes.c_int), ("_mp_size", ctypes.c_int), ("_mp_d", ctypes.c_void_p)]

gmp.__gmpz_init.argtypes = [ctypes.POINTER(mpz_t)]
gmp.__gmpz_clear.argtypes = [ctypes.POINTER(mpz_t)]
gmp.__gmpz_import.argtypes = [ctypes.POINTER(mpz_t), ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t, ctypes.c_void_p]
gmp.__gmpz_export.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_size_t), ctypes.c_int, ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t, ctypes.POINTER(mpz_t)]
gmp.__gmpz_export.restype = ctypes.c_void_p
gmp.__gmpz_mul.argtypes = [ctypes.POINTER(mpz_t), ctypes.POINTER(mpz_t), ctypes.POINTER(mpz_t)]

FENG2026B = Fraction(
    28664718063427003272977060178822533352377,
    75264000000000000000000000000000000000000,
)

def load_i64le(path):
    if path.endswith(".gz"):
        with gzip.open(path, "rb") as f:
            raw = f.read()
    else:
        with open(path, "rb") as f:
            raw = f.read()
    if len(raw) == 0 or len(raw) % 8 != 0:
        raise ValueError(f"Invalid byte length {len(raw)} (not positive multiple of 8)")
    return np.frombuffer(raw, dtype="<i8")

def verify_gmp(path, D):
    t0 = time.time()
    arr = load_i64le(path)
    N = len(arr)
    if N % 2 != 0:
        raise ValueError(f"N must be even, got {N}")
    if int(arr.min()) < 0 or int(arr.max()) > D:
        raise ValueError(f"Height out of [0, {D}]: min={int(arr.min())}, max={int(arr.max())}")
    S = sum(int(x) for x in arr)
    if 2 * S != N * D:
        raise ValueError(f"Mass violation: 2*S={2*S} != N*D={N*D}")

    # Choose 64-bit word stride W so that N * D^2 < 2^(64 * W) (strictly carry-free)
    max_possible = N * D * D
    W = 2 if max_possible < (1 << 128) else 3
    if max_possible >= (1 << (64 * W)):
        raise ValueError(f"N*D^2 exceeds {64*W}-bit Kronecker slot")

    u_arr = arr.astype(np.uint64)
    g_rev = (np.uint64(D) - u_arr)[::-1].copy()

    buf_f = np.zeros((N, W), dtype=np.uint64)
    buf_f[:, 0] = u_arr
    buf_g = np.zeros((N, W), dtype=np.uint64)
    buf_g[:, 0] = g_rev

    P, Q, R = mpz_t(), mpz_t(), mpz_t()
    gmp.__gmpz_init(ctypes.byref(P))
    gmp.__gmpz_init(ctypes.byref(Q))
    gmp.__gmpz_init(ctypes.byref(R))
    gmp.__gmpz_import(ctypes.byref(P), W * N, -1, 8, -1, 0, buf_f.ctypes.data)
    gmp.__gmpz_import(ctypes.byref(Q), W * N, -1, 8, -1, 0, buf_g.ctypes.data)
    gmp.__gmpz_mul(ctypes.byref(R), ctypes.byref(P), ctypes.byref(Q))

    out_words = np.zeros(W * (2 * N), dtype=np.uint64)
    count = ctypes.c_size_t(0)
    gmp.__gmpz_export(out_words.ctypes.data, ctypes.byref(count), -1, 8, -1, 0, ctypes.byref(R))
    gmp.__gmpz_clear(ctypes.byref(P))
    gmp.__gmpz_clear(ctypes.byref(Q))
    gmp.__gmpz_clear(ctypes.byref(R))

    slots = out_words[:W * (2 * N - 1)].reshape(2 * N - 1, W)
    # Lexicographic argmax over (w_{W-1}, ..., w_0)
    cand = np.arange(2 * N - 1)
    for col in range(W - 1, -1, -1):
        mx = slots[cand, col].max()
        cand = cand[slots[cand, col] == mx]
    best_m = int(cand[0])
    T = 0
    for col in range(W - 1, -1, -1):
        T = (T << 64) | int(slots[best_m, col])

    k_lag = (N - 1) - best_m
    i_lo = max(0, -k_lag)
    i_hi = min(N - 1, N - 1 - k_lag)
    direct = sum(int(arr[i]) * (D - int(arr[i + k_lag])) for i in range(i_lo, i_hi + 1))
    if direct != T:
        raise AssertionError(f"Direct mismatch at lag k={k_lag}: {direct} != {T}")

    frac = Fraction(2 * T, N * D * D)
    dec_floor = (frac.numerator * 10**24) // frac.denominator
    print(f"[{path}] ({time.time()-t0:.2f}s) N={N} D={D} W={W} max_m={best_m} max_k={k_lag}")
    print(f"  T     = {T}")
    print(f"  EXACT = {frac.numerator} / {frac.denominator}")
    print(f"  DEC   = 0.{dec_floor:024d}...")
    print(f"  < Feng2026b? {frac < FENG2026B} (diff = {float(frac - FENG2026B):+.6e})")
    return {"N": N, "D": D, "max_m": best_m, "max_k": k_lag, "T": T, "frac": frac}

if __name__ == "__main__":
    if len(sys.argv) < 3:
        print(f"Usage: {sys.argv[0]} <file.i64le[.gz]> <D>", file=sys.stderr)
        sys.exit(1)
    verify_gmp(sys.argv[1], int(sys.argv[2]))
