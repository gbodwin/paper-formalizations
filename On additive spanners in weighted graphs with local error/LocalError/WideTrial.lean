import LocalError.WideHits
namespace LocalError.Raised
open Finset Bernoulli Network SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V} {vs : List V}

/-- Fixed seed and any choices of shortest trees and feasible connectors. -/
structure Purchases (N : Network V) (d k : ℕ) where
  H : Finset (Sym2 V)
  U : Finset V → Finset (Sym2 V)
  J : Finset V → Finset (Sym2 V)
  init : N.Valid H ∧ H.card ≤ Fintype.card V*d ∧ N.Light d H
  trees : ∀ A, N.Valid (U A) ∧ (U A).card ≤ A.card*Fintype.card V ∧
    ∀ K, U A ⊆ K → ∀ v ∈ A, N.Rooted K v
  links : ∀ B, N.Valid (J B) ∧ (J B).card ≤ B.card*B.card*k ∧
    ∀ K, H ⊆ K → J B ⊆ K → ∀ a ∈ B, ∀ b ∈ B, N.Bridges H K a b k

def Purchases.output {d k : ℕ} (X : Purchases N d k) (A B : Finset V) :=
  X.H ∪ X.U A ∪ X.J B

theorem wide_trial_spec (hdv : vs.Nodup) (hvs : vs.toFinset = univ)
    (P : Finset (V × V)) (d b k : ℕ) (X : Purchases N d k)
    (hn : 0 < Fintype.card V)
    (ht : Fintype.card V ≤ d * (d*(k+1))) (he : Fintype.card V ≤ b * (d*1))
    (hk : b*b*k ≤ Fintype.card V*d) :
    N.ConstantTrial P 4 (601*(Fintype.card V*d))
        (wide_passed V (Fintype.card V) (6*d) ×ˢ wide_passed V (d*1) 6)
        (fun f => X.output (wide_picked vs f.1) (wide_picked vs f.2)) := by
  let H := X.H
  obtain ⟨hH,hc,hL⟩ := X.init
  let U := X.U
  let J := X.J
  have hut (A) := (X.trees A).1
  have hU (A) := (X.trees A).2.1
  have hroot (A) := (X.trees A).2.2
  have hj (B) := (X.links B).1
  have hJ (B) := (X.links B).2.1
  have hbridge (B) := (X.links B).2.2
  let m := 0
  let u := 1
  have hu : 0 < u := Nat.one_pos
  have hu' : u ≤ m+1 := le_rfl
  change H.card ≤ _ at hc
  choose F D A B _hv hf hsep h using dividedPlan hL m k
  let R := wide_passed V (Fintype.card V) (6*d)
  let S := wide_passed V (d*u) 6
  have hd : 0 < d := Nat.pos_of_mul_pos_right (hn.trans_le ht)
  have hdu := Nat.mul_pos hd hu
  have hr := wide_passed_live (6*d) hn hn
  have hs := wide_passed_live 6 hdu hn

  have hR (f) (h : f ∈ R) : (wide_picked vs f).card ≤ 24*d := by
    apply (roots_bound hdv hvs f h).trans
    unfold cap
    apply Nat.div_le_of_le_mul
    apply (Nat.mul_le_mul_left _ (min_le_left _ _)).trans
    exact le_of_eq (by ring)
  have hS (f) (h : f ∈ S) : (wide_picked vs f).card ≤ 24*b := by
    apply (roots_bound hdv hvs f h).trans
    unfold cap
    apply Nat.div_le_of_le_mul
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 4 he) (min_le_left 6 (d*u))).trans
    exact le_of_eq (by ring)
  let M := fun A B => H ∪ U A ∪ J B
  let K := fun f : Tape V (Fintype.card V) (6*d) × Tape V (d*u) 6 =>
    M (wide_picked vs f.1) (wide_picked vs f.2)
  refine ⟨hr.product hs,?_,?_⟩
  · intro f hmem
    obtain ⟨hr',hs'⟩ := mem_product.mp hmem
    refine ⟨(hH.union (hut _)).union (hj _),?_⟩
    have c3 : (U (wide_picked vs f.1)).card ≤ 24*(Fintype.card V*d) := by
      apply ((hU _).trans (Nat.mul_le_mul_right _ (hR _ hr'))).trans
      exact le_of_eq (by ring)
    have c4 : (J (wide_picked vs f.2)).card ≤ 576*(Fintype.card V*d) := by
      apply ((hJ _).trans (Nat.mul_le_mul_right k (Nat.mul_le_mul (hS _ hs') (hS _ hs')))).trans
      rw [show 24*b*(24*b)*k = 576*(b*b*k) by ring]
      exact Nat.mul_le_mul_left _ hk
    change (H ∪ U (wide_picked vs f.1) ∪ J (wide_picked vs f.2)).card ≤ _
    apply (card_union_le _ _).trans
    have c6 := card_union_le H (U (wide_picked vs f.1))
    omega
  · intro z _hz
    have inc (f) : H ⊆ K f := subset_union_left.trans subset_union_left
    have incF (f) : F z ⊆ K f := by
      have hz' : (F z).card ≤ 0 := hf z
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hz')]
      exact empty_subset _
    by_cases hl : d*(k+1) ≤ 6*(D z).card
    · have hd' : D z ≠ ∅ := by
        intro he'
        have := Nat.mul_pos hd (Nat.succ_pos k)
        rw [he',card_empty,mul_zero] at hl
        exact (not_lt_of_ge hl) this
      have ha := (hsep z).resolve_left hd'
      have hlarge : Fintype.card V ≤ (D z).card*(6*d) :=
        ht.trans ((Nat.mul_le_mul_left d hl).trans (le_of_eq (by ring)))
      obtain ⟨X,hx,hhit,hitD⟩ := wide_singleTape hdv hvs _ hn hn hlarge
      refine ⟨X ×ˢ S,product_subset_product hx (Subset.refl _),?_,?_⟩
      · change (R ×ˢ S).card ≤ _
        rw [card_product,card_product,← mul_assoc]
        exact Nat.mul_le_mul_right _ (by unfold R; omega)
      intro f hm
      obtain ⟨v,hv',hrv⟩ := not_disjoint_iff.mp (hitD _ (mem_product.mp hm).1)
      by_contra bad
      rcases h z _ (inc f) (incF f) bad with ⟨_,hnr⟩|⟨hh,_,_⟩
      · exact hnr v hv' (hroot _ _ (subset_union_right.trans subset_union_left) v hrv)
      · rw [ha,card_empty,mul_zero] at hh
        have := Nat.mul_pos hd (Nat.succ_pos m)
        exact (not_lt_of_ge hh) this
    by_cases hab : d*(m+1) ≤ 12*(A z).card ∧ d*(m+1) ≤ 12*(B z).card
    · have small (X : Finset V) (h : d*(m+1) ≤ 12*X.card) : d*u ≤ 2*(X.card*6) :=
        (Nat.mul_le_mul_left d hu').trans (h.trans (le_of_eq (by ring)))
      obtain ⟨X,hx,hhit,hitAB⟩ := wide_bothTape hdv hvs _ _ hdu hn
        (small _ hab.1) (small _ hab.2)
      refine ⟨R ×ˢ X,product_subset_product (Subset.refl _) hx,?_,?_⟩
      · change (R ×ˢ S).card ≤ _
        rw [card_product,card_product,mul_left_comm]
        exact Nat.mul_le_mul_left _ (by unfold S; omega)
      intro f hm
      obtain ⟨hy,hb⟩ := hitAB _ (mem_product.mp hm).2
      obtain ⟨a,haa,hsa⟩ := not_disjoint_iff.mp hy
      obtain ⟨b,hbb,htb⟩ := not_disjoint_iff.mp hb
      by_contra bad
      obtain ⟨_,_,hnb⟩ := (h z _ (inc f) (incF f) bad).resolve_left (fun h => hl h.1)
      exact hnb a haa b hbb (hbridge _ _ (inc f) subset_union_right a hsa b htb)
    refine ⟨R ×ˢ S,Subset.rfl,by change (R ×ˢ S).card ≤ _; omega,?_⟩
    intro f _
    by_contra bad
    obtain ⟨ha,hb,_⟩ := (h z _ (inc f) (incF f) bad).resolve_left (fun h => hl h.1)
    exact hab ⟨ha,hb⟩
end LocalError.Raised
