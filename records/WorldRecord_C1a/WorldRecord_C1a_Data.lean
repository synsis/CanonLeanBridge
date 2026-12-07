import Lean
import WorldRecord_C1a_Bridge

open Lean Elab Term

private def readU64LE (ba : ByteArray) (idx : Nat) : Nat :=
  let off := idx * 8
  let b0 := ba.get! off |>.toNat
  let b1 := ba.get! (off + 1) |>.toNat
  let b2 := ba.get! (off + 2) |>.toNat
  let b3 := ba.get! (off + 3) |>.toNat
  let b4 := ba.get! (off + 4) |>.toNat
  let b5 := ba.get! (off + 5) |>.toNat
  let b6 := ba.get! (off + 6) |>.toNat
  let b7 := ba.get! (off + 7) |>.toNat
  b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24) +
  (b4 <<< 32) + (b5 <<< 40) + (b6 <<< 48) + (b7 <<< 56)

private partial def packRange (ba : ByteArray) (shift : Nat) (lo len : Nat) : Nat :=
  if len == 0 then 0
  else if len == 1 then readU64LE ba lo
  else
    let half := len / 2
    let pLo := packRange ba shift lo half
    let pHi := packRange ba shift (lo + half) (len - half)
    pLo + (pHi <<< (shift * half))

elab "pack_witness_i64le " path:str shift:num : term => do
  let p := path.getString
  let s := shift.getNat
  let ba ← IO.FS.readBinFile p
  if ba.size % 8 != 0 then
    throwError "witness file byte size {ba.size} is not a multiple of 8"
  let n := ba.size / 8
  for i in [:n] do
    if ba.get! (i * 8 + 7) >= 128 then
      throwError "negative signed int64 at index {i}"
  let packed := packRange ba s 0 n
  return mkRawNatLit packed

namespace WorldRecordC1aCert

open WorldRecordC1a

def dCert : ℕ := 21
def BCert : ℕ := Nat.pow 2 122
def AmaxCert : ℕ := Nat.pow 2 50
def SCert : ℕ := 5743572248036459456
def MCert : ℕ := 11818608087513202412813562564852
def numCert : ℕ := 12102254681613519270721088066408448
def denCert : ℕ := 8053862834085592906083711784163041

def PCert : ℕ := pack_witness_i64le "c1a_n2097152.i64le" 122

def p19Cert : List ℕ := powList BCert 19
def b19Cert : ℕ := Nat.pow BCert (Nat.pow 2 19)
def b20Cert : ℕ := b19Cert * b19Cert
def b21Cert : ℕ := b20Cert * b20Cert

end WorldRecordC1aCert
