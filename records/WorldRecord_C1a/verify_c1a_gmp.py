import ctypes, os, sys, time
import numpy as np
from fractions import Fraction

# Independent zero-float Kronecker big-int verifier calling libgmp.so.10 directly (no C++ NTT code shared!)
gmp = ctypes.CDLL("libgmp.so.10")

class mpz_t(ctypes.Structure):
    _fields_ = [("_mp_alloc", ctypes.c_int), ("_mp_size", ctypes.c_int), ("_mp_d", ctypes.c_void_p)]

gmp.__gmpz_init.argtypes = [ctypes.POINTER(mpz_t)]
gmp.__gmpz_clear.argtypes = [ctypes.POINTER(mpz_t)]
gmp.__gmpz_import.argtypes = [ctypes.POINTER(mpz_t), ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t, ctypes.c_void_p]
gmp.__gmpz_export.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_size_t), ctypes.c_int, ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t, ctypes.POINTER(mpz_t)]
gmp.__gmpz_export.restype = ctypes.c_void_p
gmp.__gmpz_mul.argtypes = [ctypes.POINTER(mpz_t), ctypes.POINTER(mpz_t), ctypes.POINTER(mpz_t)]

def verify_gmp(path):
    t0 = time.time()
    sz = os.path.getsize(path)
    if sz == 0 or sz % 8 != 0:
        raise ValueError(f"Malformed byte length {sz} in {path}: must be a positive multiple of 8")
    arr = np.fromfile(path, dtype="<i8")
    N = len(arr)
    if not np.all(arr >= 0):
        raise ValueError(f"Negative height detected in {path}")
    S = int(sum(int(x) for x in arr))
    if S <= 0:
        raise ValueError(f"Non-positive height sum {S} in {path}")
    Amax = int(arr.max())
    # Use 128-bit (16-byte) slots per entry (128 > log2(N * Amax^2) for Amax <= 2^52)
    assert N * Amax * Amax < (1 << 128)
    buf = np.zeros((N, 2), dtype=np.uint64)
    buf[:, 0] = arr.astype(np.uint64)
    raw = buf.tobytes()

    P, Q = mpz_t(), mpz_t()
    gmp.__gmpz_init(ctypes.byref(P))
    gmp.__gmpz_init(ctypes.byref(Q))
    # Import little-endian 64-bit words
    gmp.__gmpz_import(ctypes.byref(P), 2 * N, -1, 8, -1, 0, raw)
    gmp.__gmpz_mul(ctypes.byref(Q), ctypes.byref(P), ctypes.byref(P))

    out_words = np.zeros(4 * N, dtype=np.uint64)
    count = ctypes.c_size_t(0)
    gmp.__gmpz_export(out_words.ctypes.data, ctypes.byref(count), -1, 8, -1, 0, ctypes.byref(Q))
    gmp.__gmpz_clear(ctypes.byref(P))
    gmp.__gmpz_clear(ctypes.byref(Q))

    # Each convolution entry k is (out_words[2k], out_words[2k+1]) as 128-bit uint
    hi = out_words[1:4*N-1:2]
    lo = out_words[0:4*N-2:2]
    max_hi = hi.max()
    cand = np.where(hi == max_hi)[0]
    best_k = int(cand[np.argmax(lo[cand])])
    M = (int(hi[best_k]) << 64) | int(lo[best_k])

    # Direct O(N) recomputation at best_k
    i_lo = max(0, best_k - (N - 1))
    i_hi = min(best_k, N - 1)
    direct = sum(int(arr[i]) * int(arr[best_k - i]) for i in range(i_lo, i_hi + 1))
    assert direct == M, f"Direct mismatch: {direct} != {M}"

    f = Fraction(2 * N * M, S * S)
    vh = Fraction(39104493905150013064544528629760, 26023434342829914681000605772801)
    dec = (f.numerator * 10**22) // f.denominator
    print(f"[{path}] ({time.time()-t0:.2f}s) N={N} Amax={Amax} S={S} max_k={best_k} M={M}")
    print(f"  EXACT = {dec//10**22}.{dec%10**22:022d}")
    print(f"  Exact < VH2026c? {f < vh} (diff = {float(f - vh):+.6e})")

for p in sys.argv[1:]:
    verify_gmp(p)
