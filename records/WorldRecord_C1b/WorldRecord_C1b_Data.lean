import Lean
import WorldRecord_C1b_Bridge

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

private partial def packMirrorCompRange (ba : ByteArray) (shift D n M : Nat) (lo len : Nat) : Nat :=
  if len == 0 then 0
  else if len == 1 then
    let idx := M - 1 - lo
    if idx < n then D - readU64LE ba idx else 0
  else
    let half := len / 2
    let pLo := packMirrorCompRange ba shift D n M lo half
    let pHi := packMirrorCompRange ba shift D n M (lo + half) (len - half)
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

elab "pack_witness_mirror_comp_i64le " path:str shift:num dBits:num dDen:num : term => do
  let p := path.getString
  let s := shift.getNat
  let d := dBits.getNat
  let D := dDen.getNat
  let M := Nat.pow 2 d
  let ba ← IO.FS.readBinFile p
  if ba.size % 8 != 0 then
    throwError "witness file byte size {ba.size} is not a multiple of 8"
  let n := ba.size / 8
  if n > M then
    throwError "witness length {n} exceeds 2^{d} = {M}"
  for i in [:n] do
    if ba.get! (i * 8 + 7) >= 128 then
      throwError "negative signed int64 at index {i}"
    let v := readU64LE ba i
    if v > D then
      throwError "height {v} at index {i} exceeds D = {D}"
  let packed := packMirrorCompRange ba s D n M 0 M
  return mkRawNatLit packed

namespace WorldRecordC1bCert

open WorldRecordC1b

def dCert : ℕ := 19
def NCert : ℕ := 301056
def DCert : ℕ := Nat.pow 2 50
def BCert : ℕ := Nat.pow 2 120
def SCert : ℕ := 169479461177206505472
def TCert : ℕ := 72673694116949063827421610680950084
def numCert : ℕ := 2595489075605323708122200381462503
def denCert : ℕ := 6814889626826961262446276432101376

def PCert : ℕ := pack_witness_i64le "c1b_n301056.i64le" 120
def QCert : ℕ := pack_witness_mirror_comp_i64le "c1b_n301056.i64le" 120 19 1125899906842624

def p17Cert : List ℕ := powList BCert 17
def b17Cert : ℕ := Nat.pow BCert (Nat.pow 2 17)
def b18Cert : ℕ := b17Cert * b17Cert
def b19Cert : ℕ := b18Cert * b18Cert

end WorldRecordC1bCert
