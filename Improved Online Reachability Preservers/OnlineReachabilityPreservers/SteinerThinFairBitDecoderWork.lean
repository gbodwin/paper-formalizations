import OnlineReachabilityPreservers.SteinerThinModuloSampling
import OnlineReachabilityPreservers.SteinerSeedWordValues

/-! Decode each fixed fair-bit word with a charge for every bounded residue update. -/

namespace OnlineReachabilityPreservers

open Finset

private def thinBitValue (bit : Bool) : ℕ := if bit then 1 else 0

private def thinModuloReadStep (m r : ℕ) (bit : Bool) : ℕ :=
  let next := 2*r+thinBitValue bit
  if m≤next then next-m else next

private theorem thinModuloReadStep_value {m r : ℕ} (inside : r<m) (bit : Bool) :
    thinModuloReadStep m r bit=(2*r+thinBitValue bit)%m := by
  have small : thinBitValue bit≤1 := by cases bit <;> decide
  simp only [thinModuloReadStep]
  split
  · rename_i crosses
    rw [Nat.mod_eq_sub_mod crosses,Nat.mod_eq_of_lt (by omega)]
  · rename_i fits
    rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge fits)]

private theorem thinModuloLift (m value append : ℕ) :
    (2*(value%m)+append)%m=(2*value+append)%m := by
  have form : 2*value+append=(2*(value%m)+append)+m*(2*(value/m)) := by
    calc
      _ = 2*(value%m+m*(value/m))+append := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [form,Nat.add_mul_mod_self_left]

/-- Read a big-endian word by keeping a bounded residue. Charge a bit read,
a doubling, an addition, a comparison, and a possible subtraction per bit. -/
def thinModuloScanWithWordWork (m : ℕ) (bits : List Bool) : ℕ × ℕ :=
  bits.foldl (fun state bit => (thinModuloReadStep m state.1 bit,state.2+5)) (0,1)

theorem thinModuloScanWithWordWork_spec {m : ℕ} (hm : 0<m) (bits : List Bool) :
    let decoded := thinModuloScanWithWordWork m bits
    decoded.1=binaryWordValue bits.reverse%m ∧ decoded.2=5*bits.length+1 := by
  induction bits using List.reverseRecOn with
  | nil => simp [thinModuloScanWithWordWork,binaryWordValue]
  | append_singleton bits bit previous =>
    obtain ⟨value,cost⟩ := previous
    let before := thinModuloScanWithWordWork m bits
    change before.1=binaryWordValue bits.reverse%m at value
    change before.2=5*bits.length+1 at cost
    simp only [thinModuloScanWithWordWork,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (thinModuloReadStep m before.1 bit=binaryWordValue (bits++[bit]).reverse%m) ∧
      before.2+5=5*(bits++[bit]).length+1
    constructor
    · rw [value,thinModuloReadStep_value (Nat.mod_lt _ hm),thinModuloLift]
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,binaryWordValue]
      change (2*binaryWordValue bits.reverse+thinBitValue bit)%m =
        (thinBitValue bit+2*binaryWordValue bits.reverse)%m
      rw [Nat.add_comm]
    · rw [cost,List.length_append,List.length_singleton]
      omega

variable {V : Type*}

/-- Apply the same fixed residue scan independently to each arc's bit block. -/
def thinThresholdsFromFairBitsWithWordWork (G : Arcs V) (bits : G → Fin (thinModuloWidth G.card) → Bool) :
    ThinSample G × ℕ :=
  let decoded (edge : G) := thinModuloScanWithWordWork G.card (List.ofFn (bits edge))
  ((fun edge => ⟨(decoded edge).1,by
      have m0 := card_pos.mpr ⟨edge.val,edge.property⟩
      change (thinModuloScanWithWordWork G.card (List.ofFn (bits edge))).1<G.card
      rw [(thinModuloScanWithWordWork_spec m0 _).1]
      exact Nat.mod_lt _ m0⟩),
    ∑ edge : G, (decoded edge).2)

theorem thinThresholdsFromFairBitsWithWordWork_spec (G : Arcs V)
    (bits : G → Fin (thinModuloWidth G.card) → Bool) :
    let out := thinThresholdsFromFairBitsWithWordWork G bits
    out.1=thinThresholdsFromFairBits G bits ∧ out.2=G.card*(5*thinModuloWidth G.card+1) := by
  intro out
  constructor
  · funext edge
    apply Fin.ext
    have m0 := card_pos.mpr ⟨edge.val,edge.property⟩
    change (thinModuloScanWithWordWork G.card (List.ofFn (bits edge))).1=
      (uniformBitsEquiv _ (bits edge)).val%G.card
    rw [(thinModuloScanWithWordWork_spec m0 _).1,binaryWordValue_reverse_uniformBits]
  · change (∑ edge : G, (thinModuloScanWithWordWork G.card (List.ofFn (bits edge))).2)=_
    calc
      _ = ∑ _edge : G, (5*thinModuloWidth G.card+1) := by
        apply sum_congr rfl
        intro edge _
        have m0 := card_pos.mpr ⟨edge.val,edge.property⟩
        simpa only [List.length_ofFn] using (thinModuloScanWithWordWork_spec m0 (List.ofFn (bits edge))).2
      _ = _ := by simp

theorem thinThresholdsFromFairBitsWithWordWork_bound (G : Arcs V)
    (bits : G → Fin (thinModuloWidth G.card) → Bool) :
    (thinThresholdsFromFairBitsWithWordWork G bits).2≤10*G.card^2+G.card := by
  rw [(thinThresholdsFromFairBitsWithWordWork_spec G bits).2]
  have w : thinModuloWidth G.card≤2*G.card := Nat.mul_le_mul_left _ (uniformProposalWidth_le _)
  calc
    _ ≤ G.card*(5*(2*G.card)+1) :=
      Nat.mul_le_mul_left G.card (Nat.add_le_add_right (Nat.mul_le_mul_left 5 w) 1)
    _ = _ := by ring

end OnlineReachabilityPreservers
