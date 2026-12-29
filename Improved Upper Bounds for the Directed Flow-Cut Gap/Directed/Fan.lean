import Directed.Charge
namespace Directed.Witness
open Finset
variable {V I K : Type} [Fintype I] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {h D r : ℕ}
    {R : V → V → Prop} [DecidableRel R] {ε M : K}
    {d : I → V → K} {q : I → Tile V h} {b : Fin h → V} {P : Fin h → Finset (Fin h)}
    {root : V → Fin h}

omit [DecidableEq V] in
theorem roots (hh : 0 < h) (b : Fin h → V) (R : V → V → Prop) [DecidableRel R] :
    ∃ root : V → Fin h, ∀ x k, R x (b k) → root x ≤ k ∧ R x (b (root x)) := by
  have aux : ∀ x, ∃ i, ∀ k, R x (b k) → i ≤ k ∧ R x (b i) := by
    intro x
    let S := univ.filter (fun k => R x (b k))
    by_cases e : S.Nonempty
    · exact ⟨S.min' e,fun k hk => ⟨min'_le S k (mem_filter.mpr ⟨mem_univ _,hk⟩),
        (mem_filter.mp (min'_mem S e)).2⟩⟩
    exact ⟨⟨0,hh⟩,fun k hk => (e ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩).elim⟩
  exact Classical.axiomOfChoice aux

def fan (R : V → V → Prop) [DecidableRel R] (b : Fin h → V)
    (P : Fin h → Finset (Fin h)) (root : V → Fin h) (d : V → K) (x : V) :=
  ∑ z ∈ P (root x), fee R d x (b z)

omit [DecidableEq V] in
theorem fan_nn (x : V) (d : V → K) : 0 ≤ fan R b P root d x :=
  sum_nonneg fun _ _ => fee_nn _ _ _

theorem fan_cost (hm : 0 ≤ M) (hs : Scarce R d q M)
    (hp : ∀ k, (P k).card ≤ D) (x : V) :
    (∑ i, if x ∈ (q i).used then fan R b P root (d i) x else 0) ≤ D*M := by
  calc
    _ = ∑ z ∈ P (root x), ∑ i, if x ∈ (q i).used then fee R (d i) x (b z) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases e : x ∈ (q i).used <;> simp [e,fan]
    _ ≤ ∑ _ ∈ P (root x), M := sum_le_sum fun _ _ => fee_sum hm hs _ _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hp _)) hm

theorem fan_high (ht : TransitiveOn R) (hb : ∀ x y, x ≤ y → R (b x) (b y))
    (hc : Shared P) (he : 0 < ε) (hr : r ≤ h)
    (ho : ∀ x k, R x (b k) → root x ≤ k ∧ R x (b (root x)))
    {u : V → K} {s : Tile V h} (hg : Good R u ε s)
    (ha : (clean R b P u s ε r).Nonempty)
    {x : V} (hx : x ∈ s.heads) : h*ε/2 ≤ fan R b P root u x := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨_,hk',hlow⟩ := mem_filter.mp hk
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,eq⟩ := mem_image.mp hk'
  have across := hg.across i j
  have gap := hg.gap i j
  rw [eq] at across gap
  obtain ⟨h1,h2⟩ := ho _ _ across
  obtain ⟨z,hz,hz',h3,h4⟩ := hc _ _ h1
  have hbound := charge_pair (R := R) (b := b) u hz'
  have hsmall := fee_hit (hb _ _ h4) u
  have hh := fee_hit (ht h2 (hb _ _ h3)) u
  have hfee := fee_nn (R := R) u (b k) (b z)
  have hbig : h*ε/2 ≤ fee R u (s.front i) (b z) := by
    linarith only [hbound,hlow,hsmall,hh,hfee,gap,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hr) he.le]
  exact hbig.trans (single_le_sum (fun _ _ => fee_nn _ _ _) hz)

variable [Fintype V]

theorem all_clean (ht : TransitiveOn R) (hb : ∀ x y, x ≤ y → R (b x) (b y))
    (hin : Function.Injective b) (hc : Shared P) (he : 0 < ε) (hr : r ≤ h)
    (ho : ∀ x k, R x (b k) → root x ≤ k ∧ R x (b (root x)))
    (hg : ∀ i, Good R (d i) ε (q i)) (hp : ∀ k, (P k).card ≤ D)
    (hm : 0 ≤ M) (hs : Scarce R d q M) :
    (∑ i, ((clean R b P (d i) (q i) ε r).card : K)) * (h*(h*ε/2)) ≤
      r * (Fintype.card V * (D*M)) := by
  let cost (i : I) (x : V) := if x ∈ (q i).used then fan R b P root (d i) x else (0:K)
  have h0 (i x) : 0 ≤ cost i x := by unfold cost; split; exact fan_nn _ _; exact le_rfl
  rw [sum_mul]
  calc
    _ ≤ ∑ i, (r:K) * ∑ x, cost i x := by
      apply sum_le_sum
      intro i _
      let U := clean R b P (d i) (q i) ε r
      by_cases hit : U.Nonempty
      · have hle := clean_size (R := R) ht hb hin hc he (hg i) (r := r)
        refine mul_le_mul (Nat.cast_le.mpr hle) ?_ (by positivity) (by positivity)
        calc
          _ = ∑ _ ∈ (q i).heads, h*ε/2 := by rw [sum_const,nsmul_eq_mul,(hg i).heads]
          _ ≤ ∑ x ∈ (q i).heads, cost i x := by
            apply sum_le_sum
            intro x hx
            have hx' := (hg i).head_mem hx
            simpa only [cost,hx',↓reduceIte] using
              (fan_high (R := R) ht hb hc he hr ho (hg i) hit hx)
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => h0 i x)
      · have hzero : U.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hit)
        change (U.card:K) * _ ≤ _
        rw [hzero,Nat.cast_zero,zero_mul]
        exact mul_nonneg (by positivity) (sum_nonneg fun x _ => h0 i x)
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (sum_le_sum (s := univ) fun x _ =>
        fan_cost (root := root) (b := b) hm hs hp x).trans_eq (by simp [nsmul_eq_mul])
end Directed.Witness
