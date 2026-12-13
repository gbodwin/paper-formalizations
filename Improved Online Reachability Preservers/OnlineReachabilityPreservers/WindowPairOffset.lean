import OnlineReachabilityPreservers.WindowPairGrid

/-! Separate both ranks when their coarse blocks differ by a fixed offset. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Finset
variable {p L g m c t : ℕ} {s u : Finset (Fin p)} {a b : Fin p → ℕ}

def Ordered (s : Finset (Fin p)) (a b : Fin p → ℕ) : Prop :=
  ∀ i, a i ≤ b i ∧ b i ≤ rank s i

theorem offset {k : ℕ} (order : Ordered s a b) (pos : 0 < L)
    (part : u ⊆ s) (lower : m ≤ 2*u.card) (upper : u.card ≤ m)
    (diff : ∀ i ∈ u, b i/L/g = a i/L/g + k) (same : k = 0 → g = 1) :
    Pack s a b L m (s.card/L/g*L + L) := by
  let D := s.card/L/g
  let here (i : Fin p) : Fin (D+1) := ⟨rank s i/L/g,Nat.lt_succ_of_le
    (Nat.div_le_div_right (Nat.div_le_div_right (rank_le s i)))⟩
  have bound (i) := (order i).2.trans (rank_le s i)
  let low (i : Fin p) : Fin (D+1) := ⟨a i/L/g,Nat.lt_succ_of_le
    (Nat.div_le_div_right (Nat.div_le_div_right ((order i).1.trans (bound i))))⟩
  obtain ⟨v,vu,credit,choice⟩ := exists_fifth_equal_or_cut u here low
  have away (nz : k ≠ 0) (i) (hi : i ∈ v) (j) (hj : j ∈ v) : rank s i/L/g ≠ a j/L/g := by
    rcases choice with eq | ne
    · have h : rank s i/L/g = a i/L/g := congrArg Fin.val (eq i hi)
      have le : b i/L/g ≤ rank s i/L/g := Nat.div_le_div_right (Nat.div_le_div_right (order i).2)
      have := diff i (vu hi)
      omega
    exact fun e => ne i hi j hj (Fin.ext e)
  obtain ⟨f,mono,fit,refineGrid,one,load⟩ := grid (vu.trans part) pos g
  let K := D + v.card/L
  let actual (i : Fin p) : Fin (K+1) := ⟨f (rank s i),Nat.lt_succ_of_le (fit _ (rank_le s i))⟩
  let high (i : Fin p) : Fin (K+1) := ⟨f (b i),Nat.lt_succ_of_le (fit _ (bound i))⟩
  have capacity (j) : (v.filter fun i => actual i = j).card ≤ L := by
    refine (card_le_card ?_).trans (load j.val)
    exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,congrArg Fin.val (mem_filter.mp hi).2⟩
  obtain ⟨w,wv,cost,tag,width,agree,force⟩ := halfSix_sparse_tags v pos actual high capacity
  let label (i) := (tag i).val
  have eqHigh {i z} (hi : i ∈ w) (hz : z ∈ w) (e : label i = label z) :
      f (b i) = f (b z) := congrArg Fin.val (agree i hi z hz (Fin.ext e))
  have sep : Separate s w label b := by
    intro i z R hi hz hr e left right
    have hit : actual R = high i :=
      Fin.ext (le_antisymm (mono right) ((eqHigh hi hz e).trans_le (mono left)))
    exact congrArg Fin.val (force R hr i hi hit)
  refine ⟨K+v.card/L+1,?_,w,wv.trans (vu.trans part),by omega,label,
    fun i _ => (tag i).isLt,?_,?_,sep⟩
  · have pay := (Nat.div_mul_le_self v.card L).trans ((card_le_card vu).trans upper)
    unfold K D
    simp only [add_mul,one_mul]
    omega
  · intro j
    by_cases h : ∃ i, label i = j
    · obtain ⟨i,rfl⟩ := h
      refine (card_le_card ?_).trans (width (tag i))
      exact fun z h => mem_filter.mpr ⟨(mem_filter.mp h).1,Fin.ext (mem_filter.mp h).2⟩
    push Not at h
    simp [h]
  intro i z R hi hz hr e left right
  have di := diff i (vu (wv hi))
  have dz := diff z (vu (wv hz))
  have hit := eqHigh hi hz e
  have base := refineGrid _ _ hit
  have l : a z/L/g ≤ rank s R/L/g := Nat.div_le_div_right (Nat.div_le_div_right left)
  have r : rank s R/L/g ≤ a i/L/g := Nat.div_le_div_right (Nat.div_le_div_right right)
  by_cases zero : k = 0
  · have unit := same zero
    have equal : actual R = high i := by
      apply Fin.ext
      change f (rank s R) = f (b i)
      rw [one unit,one unit]
      simp only [unit,Nat.div_one] at l r di dz base
      omega
    exact congrArg Fin.val (force R hr i hi equal)
  exact (away zero R (wv hr) i (wv hi) (by omega)).elim

end OnlineReachabilityPreservers.WindowPair
