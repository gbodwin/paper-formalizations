import Directed.Overlap
namespace Directed.Witness
open Finset
variable {V I K : Type} [Fintype I] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {h D r : ℕ}

def Scarce (R : V → V → Prop) (d : I → V → K) (q : I → Tile V h) (M : K) :=
  ∀ u x y, R x y → (∑ i, if u ∈ (q i).used then gain (d i) x y else 0) ≤ M

variable {R : V → V → Prop} [DecidableRel R] {ε M : K}
  {d : I → V → K} {q : I → Tile V h} {b : Fin h → V} {P : Fin h → Finset (Fin h)}

def fee (R : V → V → Prop) [DecidableRel R] (d : V → K) (x y : V) :=
  if R x y then gain d x y else 0

def charge (R : V → V → Prop) [DecidableRel R] (b : Fin h → V)
    (P : Fin h → Finset (Fin h)) (d : V → K) (k : Fin h) :=
  ∑ z ∈ P k, (fee R d (b k) (b z) + fee R d (b z) (b k))

omit [IsStrictOrderedRing K] [DecidableEq V] in
theorem fee_nn (d : V → K) (x y : V) : 0 ≤ fee R d x y := by
  unfold fee gain
  split
  · exact le_max_left _ _
  · exact le_rfl

omit [DecidableEq V] in
theorem charge_nn (d : V → K) (k : Fin h) : 0 ≤ charge R b P d k :=
  sum_nonneg fun _ _ => add_nonneg (fee_nn _ _ _) (fee_nn _ _ _)

omit [IsStrictOrderedRing K] [DecidableEq V] in
theorem fee_hit {x y : V} (hr : R x y) (d : V → K) : d y - d x ≤ fee R d x y := by
  simp only [fee,hr,↓reduceIte,gain,le_max_iff,le_refl,or_true]

omit [DecidableEq V] in
theorem charge_pair (d : V → K) {k z : Fin h} (hz : z ∈ P k) :
    fee R d (b k) (b z) + fee R d (b z) (b k) ≤ charge R b P d k :=
  single_le_sum (fun _ _ => add_nonneg (fee_nn _ _ _) (fee_nn _ _ _)) hz

omit [IsStrictOrderedRing K] in
theorem fee_sum (hm : 0 ≤ M) (hs : Scarce R d q M) (u x y : V) :
    (∑ i, if u ∈ (q i).used then fee R (d i) x y else 0) ≤ M := by
  by_cases e : R x y
  · simpa only [fee,e,↓reduceIte] using hs u x y e
  · simpa [fee,e]

theorem charge_bound (hm : 0 ≤ M) (hs : Scarce R d q M)
    (hp : ∀ k, (P k).card ≤ D) (u : V) (k : Fin h) :
    (∑ i, if u ∈ (q i).used then charge R b P (d i) k else 0) ≤ D*(2*M) := by
  calc
    _ = ∑ z ∈ P k, ∑ i,
        ((if u ∈ (q i).used then fee R (d i) (b k) (b z) else 0) +
         (if u ∈ (q i).used then fee R (d i) (b z) (b k) else 0)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases e : u ∈ (q i).used <;> simp [e,charge]
    _ ≤ ∑ _ ∈ P k, 2*M := by
      apply sum_le_sum
      intro z _
      rw [sum_add_distrib,two_mul]
      exact add_le_add (fee_sum hm hs _ _ _) (fee_sum hm hs _ _ _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hp k)) (by positivity)

def Shared (P : Fin h → Finset (Fin h)) :=
  ∀ x y, x ≤ y → ∃ z ∈ P x, z ∈ P y ∧ x ≤ z ∧ z ≤ y

def TransitiveOn (R : V → V → Prop) := ∀ {x y z}, R x y → R y z → R x z

omit [DecidableEq V] in
theorem bridge (ht : TransitiveOn R) (hb : ∀ x y, x ≤ y → R (b x) (b y))
    (hc : Shared P) (i j : Fin h) (hij : R (b i) (b j)) (d : V → K) :
    d (b j) - d (b i) ≤ charge R b P d i + charge R b P d j := by
  have h : ∃ z ∈ P i, z ∈ P j ∧ R (b i) (b z) ∧ R (b z) (b j) := by
    rcases le_total i j with he | he
    · obtain ⟨z,hi,hj,h1,h2⟩ := hc i j he
      exact ⟨z,hi,hj,hb _ _ h1,hb _ _ h2⟩
    · obtain ⟨z,hj,hi,h1,h2⟩ := hc j i he
      exact ⟨z,hi,hj,ht hij (hb _ _ h1),ht (hb _ _ h2) hij⟩
  obtain ⟨z,hi,hj,h1,h2⟩ := h
  have e1 := charge_pair (R := R) (b := b) d hi
  have e2 := charge_pair (R := R) (b := b) d hj
  linarith only [e1,e2,fee_hit h1 d,fee_hit h2 d,
    fee_nn (R := R) d (b z) (b i),fee_nn (R := R) d (b j) (b z)]

def clean (R : V → V → Prop) [DecidableRel R] (b : Fin h → V)
    (P : Fin h → Finset (Fin h)) (d : V → K) (s : Tile V h) (ε : K) (r : ℕ) :=
  univ.filter fun k => b k ∈ s.tails ∧ charge R b P d k < r*ε/2

omit [Fintype I] in
theorem clean_size (ht : TransitiveOn R) (hb : ∀ x y, x ≤ y → R (b x) (b y))
    (hin : Function.Injective b) (hc : Shared P) (he : 0 < ε)
    {u : V → K} {s : Tile V h} (hg : Good R u ε s) :
    (clean R b P u s ε r).card ≤ r := by
  classical
  let S := clean R b P u s ε r
  by_cases hn : S.Nonempty
  · have pick : ∀ k ∈ S, ∃ i, s.back i = b k := by
      intro k hk
      obtain ⟨i,_,e⟩ := mem_image.mp (mem_filter.mp hk).2.1
      exact ⟨i,e⟩
    have : Nonempty (Fin h) := ⟨hn.choose⟩
    choose! f hf using pick
    obtain ⟨k,hk,hmin⟩ := exists_min_image S f hn
    apply card_le_card_of_injOn (t := range r) (fun j => (f j).val - (f k).val) _ _ |>.trans
    · rw [card_range]
    · intro j hj
      have hle := hmin j hj
      have hrel := hg.order _ _ hle
      have hsep := hg.sep _ _ hle
      rw [hf _ hk,hf _ hj] at hrel hsep
      have e := bridge (R := R) (b := b) ht hb hc k j hrel u
      have hlt : ((f j).val - ((f k).val:K))*ε < (r:K)*ε := by
        linarith only [hsep,e,(mem_filter.mp hk).2.2,(mem_filter.mp hj).2.2]
      have he' := lt_of_mul_lt_mul_right hlt he.le
      rw [← Nat.cast_sub (show (f k).val ≤ (f j).val from hle)] at he'
      exact mem_range.mpr (Nat.cast_lt.mp he')
    · intro i hi j hj h
      have h1 := hmin i hi
      have h2 := hmin j hj
      change (f i).val - (f k).val = (f j).val - (f k).val at h
      have eq : f i = f j := Fin.ext (by omega)
      exact hin ((hf _ hi).symm.trans (eq ▸ hf _ hj))
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).le.trans (Nat.zero_le _)
end Directed.Witness
