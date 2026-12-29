import LocalError.FourRun
namespace LocalError.DP
open Finset SimpleGraph Network Ordered Bits
variable {Ω : Type} {m n q : ℕ}

abbrev Codes (m q : ℕ) := Fin q → Fin (2^width m)

def expand (m q : ℕ) : Codes m q ≃ Supply m q :=
  Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv.symm

def decode (e : Ω ≃ Fin m) : (q : ℕ) → Codes m q → Option Ω × ℕ
  | 0,_ => (none,0)
  | q+1,f =>
    if h : (f 0).val < m then (some (e.symm ⟨(f 0).val,h⟩),1)
    else
      let z := decode e q (Fin.tail f)
      (z.1,z.2+1)

theorem decode_eq (e : Ω ≃ Fin m) (f : Codes m q) :
    decode e q f = Bits.read e q (expand m q f) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [decode,Bits.read]
    have h : unpack e (expand m (q+1) f 0) =
        if h : (f 0).val < m then some (e.symm ⟨(f 0).val,h⟩) else none := by
      change unpack e (finFunctionFinEquiv.symm (f 0)) = _
      simp [unpack]
    rw [h]
    split
    · rfl
    · rw [ih]
      rfl

abbrev Packed (n j q : ℕ) := Codes (stackSize n ((fifth n)^2) j) q

def packed (L : Table n) (j q : ℕ) (f : Packed n j q) : Option (Outcome n) :=
  if clean L then
    let r := fifth n
    let z := decode (stackCode n (r^2) j) q f
    let b := width (stackSize n (r^2) j) * z.2
    match z.1 with
    | none => some ⟨false,z.2,b,⟨∅,0,0⟩⟩
    | some g => some ⟨true,z.2,b,execute (graph L) (List.finRange n) (weight L) r g⟩
  else none

theorem packed_eq (L : Table n) (j q : ℕ) (f : Packed n j q) :
    packed L j q f = DP.run L j q (expand _ q f) := by
  unfold packed DP.run binary
  split
  · dsimp only
    rw [decode_eq]
    cases (Bits.read _ _ _).1 <;> rfl
  · rfl

theorem packed_spec (L : Table n) (hc : clean L = true) (hn : 0 < n)
    (P : Finset (Fin n × Fin n)) (j q : ℕ) :
    ∃ D : Finset (Packed n j q),
      (2^q*128^j)*D.card ≤ (128^j+2^q*P.card)*Fintype.card (Packed n j q) ∧
      ∀ f : Packed n j q, ∃ o, packed L j q f = some o ∧ bounded (fifth n) j q o ∧
        (model L hc).Valid o.result.edges ∧
        o.result.edges.card ≤ j*(244800*(n*(fifth n)^2)) ∧
        o.result.edges.card^5 ≤ (979200*j)^5*n^7 ∧
        (f ∉ D → (model L hc).Spans P o.result.edges 4) := by
  obtain ⟨E,he,h⟩ := DP.run_spec L hc hn P j q
  let e := expand (stackSize n ((fifth n)^2) j) q
  refine ⟨E.map e.symm.toEmbedding,?_,?_⟩
  · rw [card_map,Fintype.card_congr e]
    exact he
  intro f
  obtain ⟨o,ho,hb,hv,hs,hp,hg⟩ := h (e f)
  rw [packed_eq]
  refine ⟨o,ho,hb,hv,hs,hp,fun hf => hg (fun hm => hf ?_)⟩
  exact mem_map.mpr ⟨e f,hm,e.symm_apply_apply f⟩
end LocalError.DP
