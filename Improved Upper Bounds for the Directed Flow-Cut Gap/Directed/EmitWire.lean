import Directed.EmitProduce
import Mathlib.Logic.Equiv.Fin.Basic
namespace Directed.Emit
open Poly
variable {V : Type} {n k e : ℕ} (ix : V ≃ Fin n)

def offset (e : ℕ) : Position V n e ≃ Fin (packetBits n e) :=
  let q : PairIndex e ≃ Fin ((e+2)+(e+2)) := finSumFinEquiv
  let r := (Equiv.sumCongr (Equiv.refl (Fin (n+1))) q).trans finSumFinEquiv
  let x := ((Equiv.prodCongr ix q).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm ..))
  let y := ((Equiv.prodCongr (Equiv.refl (Fin n)) r).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm ..))
  (Equiv.sumCongr x y).trans finSumFinEquiv

abbrev Wire (n e : ℕ) := Vector Bool (packetBits n e)

def buffer (p : Packet V n e) : Packet V n e :=
  let x := Vector.ofFn fun j => p.1 (ix.symm j)
  let y := Vector.ofFn p.2
  (fun j => x.get (ix j),y.get)

theorem buffer_eq (p : Packet V n e) : buffer ix p = p := by
  apply Prod.ext
  · funext j
    change (Vector.ofFn fun i => p.1 (ix.symm i))[(ix j).val] = _
    simp only [Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]
  funext j
  change (Vector.ofFn p.2)[j.val] = _
  rw [Vector.getElem_ofFn]

def serialize (p : Packet V n e) : Wire n e :=
  let q := buffer ix p
  Vector.ofFn fun i => write q ((offset ix e).symm i)

def parseWord (f : Fin k → Bool) : Word k := ⟨Nat.ofBits f,Nat.ofBits_lt_two_pow f⟩
def parsePair (f : PairIndex e → Bool) : Fraction e :=
  (parseWord fun i => f (.inl i), parseWord fun i => f (.inr i))

def parse (w : Wire n e) : Packet V n e :=
  let bit := fun i => w.get (offset ix e i)
  (fun j => parsePair fun i => bit (.inl (j,i)),
    fun j => (parseWord fun i => bit (.inr (j,.inl i)),parsePair fun i => bit (.inr (j,.inr i))))

theorem bit_at (p : Packet V n e) (i : Position V n e) :
    (serialize ix p).get (offset ix e i) = write p i := by
  change (serialize ix p)[(offset ix e i).val] = _
  simp only [serialize,buffer_eq,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

theorem word_back (w : Word k) : parseWord (binary w) = w := by
  apply binary_inj
  funext i
  simp only [binary,parseWord,Nat.testBit_ofBits,i.isLt,↓reduceDIte]

theorem pair_back (p : Fraction e) : parsePair (pairBits p) = p :=
  Prod.ext (word_back _) (word_back _)

theorem roundtrip (p : Packet V n e) : parse ix (serialize ix p) = p := by
  simp only [parse,bit_at,write,Sum.elim_inl,Sum.elim_inr,pair_back,word_back]

theorem bit_back (f : Fin k → Bool) (i : Fin k) : binary (parseWord f) i = f i := by
  simp only [binary,parseWord,Nat.testBit_ofBits,i.isLt,↓reduceDIte,Fin.eta]

theorem all_bits (w : Wire n e) : serialize ix (parse ix w) = w := by
  have h (j : Fin (packetBits n e)) : (serialize ix (parse ix w)).get j = w.get j := by
    obtain ⟨i,rfl⟩ := (offset ix e).surjective j
    rw [bit_at]
    rcases i with ⟨x,i|i⟩ | ⟨k,i|(i|i)⟩ <;>
      simp only [write,parse,parsePair,pairBits,Sum.elim_inl,Sum.elim_inr,bit_back]
  ext j hj
  exact h ⟨j,hj⟩
end Directed.Emit
