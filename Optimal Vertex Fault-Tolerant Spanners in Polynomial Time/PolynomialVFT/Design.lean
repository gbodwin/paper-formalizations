import PolynomialVFT.Hash
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable {I R : Type} [Fintype I] [Fintype R] [Fintype V]

theorem tail_count {A : Type} [Fintype A] (g : A → ℕ) (b : ℕ) :
    b * count (fun x => b < g x) ≤ ∑ x, g x := by
  rw [count_def,card_filter,mul_sum]
  apply sum_le_sum
  intro i _
  split <;> simp_all
  omega

omit [DecidableEq V] [Fintype R] in
theorem bounded_pairs {h : I → V → R} {f : ℕ} (hf : 1 ≤ f)
    (hn : f ≤ Fintype.card V) (hc : Sparse h f) (u v : V) :
    20 * count (fun i => 20 * Fintype.card V < f * (pair h (i,h i u,h i v)).card)
      ≤ 3 * Fintype.card I := by
  have h0 := tail_count (fun i => f*(pair h (i,h i u,h i v)).card) (20*Fintype.card V)
  rw [← mul_sum] at h0
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card V by omega)
  nlinarith only [h0.trans (mass_bound hn hc u v)]

omit [Fintype R] in
theorem clean_lower {h : I → V → R} {f : ℕ} (hf : 1 ≤ f)
    (hn : f ≤ Fintype.card V) (hc : Sparse h f) (u v : V) (huv : u ≠ v)
    (F : Finset V) (hF : F.card ≤ f) (hd : Disjoint F s(u,v).toFinset)
    [Fintype R] : Fintype.card I ≤ 10 * clean (sets h f) s(u,v) F := by
  let C := fun i => h i u = h i v
  let B := fun i => 20*Fintype.card V < f*(pair h (i,h i u,h i v)).card
  let P := fun x i => h i x = h i u ∨ h i x = h i v
  let Z := fun i => ∃ x ∈ F, P x i
  have hc' : 4*count C ≤ Fintype.card I := by
    exact le_trans (Nat.mul_le_mul_right _ (by simpa using
      (Nat.mul_le_mul_left 4 hf : 4*1 ≤ 4*f))) (hc u v huv)
  have hb : 20*count B ≤ 3*Fintype.card I := bounded_pairs hf hn hc u v
  have hz : 2*count Z ≤ Fintype.card I := by
    have hx (x) (hh : x ∈ F) : 2*f*count (P x) ≤ Fintype.card I := by
      have hxu : x ≠ u := fun he => disjoint_left.mp hd hh (by simp [he,Sym2.toFinset_mk_eq])
      have hxv : x ≠ v := fun he => disjoint_left.mp hd hh (by simp [he,Sym2.toFinset_mk_eq])
      have ho : count (P x) ≤ count (fun i => h i x = h i u) +
          count (fun i => h i x = h i v) := count_or _ _
      nlinarith only [Nat.mul_le_mul_left f ho,hc x u hxu,hc x v hxv]
    have ht := sum_le_sum hx
    rw [← mul_sum,sum_const,smul_eq_mul] at ht
    apply Nat.le_of_mul_le_mul_left _ (show 0 < f by omega)
    have hh : count Z ≤ ∑ x ∈ F, count (P x) := count_some F P
    nlinarith only [ht,Nat.mul_le_mul_right (Fintype.card I) hF,Nat.mul_le_mul_left f hh]
  let bad := fun i => C i ∨ B i ∨ Z i
  have good : Fintype.card I ≤ 10 * count (fun i => ¬bad i) := by
    have ho : count bad ≤ count C + (count B + count Z) :=
      (count_or C (fun i => B i ∨ Z i)).trans (Nat.add_le_add_left (count_or B Z) _)
    have hh := count_not bad
    omega
  refine good.trans (Nat.mul_le_mul_left _ ?_)
  rw [clean,count_def,count_def]
  apply card_le_card_of_injOn (fun i => (i,h i u,h i v))
  · intro i hi
    have hgood : ¬bad i := (mem_filter.mp hi).2
    have hne : h i u ≠ h i v := fun h => hgood (.inl h)
    have hsmall : f * (pair h (i,h i u,h i v)).card ≤ 20*Fintype.card V :=
      le_of_not_gt (fun h => hgood (.inr (.inl h)))
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold sets
    rw [ite_eq_left (And.intro hne hsmall)]
    constructor
    · simp [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff,pair]
    · exact disjoint_left.mpr (fun x hx hm => hgood (.inr (.inr ⟨x,hx,(mem_filter.mp hm).2⟩)))
  · intro i _ j _ h
    exact congrArg Prod.fst h

theorem design_hash {h : I → V → R} {f D : ℕ} (hf : 1 ≤ f)
    (hn : f ≤ Fintype.card V) (hc : Sparse h f) (hr : Fintype.card R ≤ 4*D*f) :
    Design (sets h f) f 20 (160*D^2) (10*(2+2*D)) := by
  constructor
  · intro i
    unfold sets
    split
    · exact ‹_ ∧ _›.2
    · simp
  · refine Sym2.ind ?_
    intro u v he
    have huv : u ≠ v := by simpa using he
    have hh := clean_lower hf hn hc u v huv ∅ (by simp) (by simp)
    have hl : clean (sets h f) s(u,v) ∅ ≤ hits (sets h f) s(u,v) :=
      count_mono fun _ h => h.1
    rw [Fintype.card_prod,Fintype.card_prod]
    apply le_trans (Nat.mul_le_mul (hh.trans (Nat.mul_le_mul_left _ hl)) (Nat.mul_le_mul hr hr))
    exact le_of_eq (by ring)
  · refine Sym2.ind ?_
    intro u v he F hF hd
    have huv : u ≠ v := by simpa using he
    exact (hits_upper hc hr u v huv).trans
      ((Nat.mul_le_mul_left _ (clean_lower hf hn hc u v huv F hF hd)).trans
        (le_of_eq (by ring)))

theorem deterministic [Nonempty I] [Nonempty R] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (k f D : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hn : f ≤ Fintype.card V) (h : I → V → R) (hc : Sparse h f)
    (hr : Fintype.card R ≤ 4*D*f) :
    Result G (output G w (fast (sets h f) (2*k-1) (10*(2+2*D)))) w k f
      (2*(160*D^2*(10*(2+2*D)))*20^2) :=
  fast_bound G w hw k f hk hf (design_hash hf hn hc hr)

end PolynomialVFT
