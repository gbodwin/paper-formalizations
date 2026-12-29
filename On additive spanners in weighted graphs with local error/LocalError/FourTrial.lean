import LocalError.FourMap
namespace LocalError.DP
open Finset SimpleGraph Network Ordered Bernoulli
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
    {w : Sym2 V → ℚ} {vs : List V}

/-- All-pairs parameter regime. The frozen preliminary purchases have
cardinality at most twice zero. The neighborhoods only enter the analysis. -/
theorem trial_spec (hdv : vs.Nodup) (hvs : vs.toFinset = univ)
    (hw : ∀ e, (w e : ℝ) = N.w e) (P : Finset (V × V)) (d b k : ℕ)
    (hn : 0 < Fintype.card V)
    (ht : Fintype.card V ≤ d * (d*(k+1))) (he : Fintype.card V ≤ 2*b * (d*1))
    (hcap : 2*(d*1) ≤ Fintype.card V*6) (hk : b*b*k ≤ Fintype.card V*d) :
    N.ConstantTrial P 4 (153*(Fintype.card V*d))
        (passed V (Fintype.card V) (6*d) ×ˢ passed V (d*1) 6)
        (fun f => graphMap N.G vs w d k (picked vs f.1) (picked vs f.2)) := by
  let m := 0
  let u := 1
  have hu : 0 < u := Nat.one_pos
  have hu' : u ≤ m+1 := le_rfl
  have hv' (v : V) : v ∈ vs := List.mem_toFinset.mp (hvs.symm ▸ mem_univ v)
  obtain ⟨hH,hc,hL⟩ := seed_spec hv' hw d
  let H := seed N.G vs w d
  change H.card ≤ _ at hc
  choose F D A B _hv hf hsep h using dividedPlan hL m k
  let R := passed V (Fintype.card V) (6*d)
  let S := passed V (d*u) 6
  have hd : 0 < d := Nat.pos_of_mul_pos_right (hn.trans_le ht)
  have hdu := Nat.mul_pos hd hu
  have hr := passed_live (6*d) hn hn
  have hs := passed_live 6 hdu hn
  have hR (f) (h : f ∈ R) : (picked vs f).card ≤ 6*d := by
    apply (bounded hdv hvs f h).trans
    rw [Nat.mul_div_cancel_left _ hn]
    exact min_le_left _ _
  have hS (f) (h : f ∈ S) : (picked vs f).card ≤ 12*b := by
    apply (bounded hdv hvs f h).trans
    apply Nat.div_le_of_le_mul
    apply (Nat.mul_le_mul he (min_le_left 6 (d*u))).trans
    exact le_of_eq (by ring)
  let U := fun A => (gather vs A (DP.tree N.G vs w)).edges
  let J := fun B => (gather vs B (links N.G vs w H k B)).edges
  have hut (A : Finset V) : N.Valid (U A) := (trees_spec hv' hw A).1
  have hU (A : Finset V) : (U A).card ≤ A.card * Fintype.card V := (trees_spec hv' hw A).2.1
  have hroot (A : Finset V) := (trees_spec hv' hw A).2.2
  have hj (B : Finset V) : N.Valid (J B) := (bridges_spec hv' hw H k B).1
  have hJ (B : Finset V) : (J B).card ≤ B.card*B.card*k := (bridges_spec hv' hw H k B).2.1
  have hbridge (B : Finset V) := (bridges_spec hv' hw H k B).2.2
  let M := fun A B => H ∪ U A ∪ J B
  let K := fun f : Tape V (Fintype.card V) (6*d) × Tape V (d*u) 6 =>
    M (picked vs f.1) (picked vs f.2)
  refine ⟨hr.product hs,?_,?_⟩
  · intro f hmem
    obtain ⟨hr',hs'⟩ := mem_product.mp hmem
    refine ⟨(hH.union (hut _)).union (hj _),?_⟩
    have c3 : (U (picked vs f.1)).card ≤ 6*(Fintype.card V*d) := by
      apply ((hU _).trans (Nat.mul_le_mul_right _ (hR _ hr'))).trans
      exact le_of_eq (by ring)
    have c4 : (J (picked vs f.2)).card ≤ 144*(Fintype.card V*d) := by
      apply ((hJ _).trans (Nat.mul_le_mul_right k (Nat.mul_le_mul (hS _ hs') (hS _ hs')))).trans
      rw [show 12*b*(12*b)*k = 144*(b*b*k) by ring]
      exact Nat.mul_le_mul_left _ hk
    change (H ∪ U (picked vs f.1) ∪ J (picked vs f.2)).card ≤ _
    apply (card_union_le _ _).trans
    have c6 := card_union_le H (U (picked vs f.1))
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
      obtain ⟨X,hx,hhit,hitD⟩ := singleTape hdv hvs _ hn hn hlarge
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
      obtain ⟨X,hx,hhit,hitAB⟩ := bothTape hdv hvs _ _ hdu hn
        (small _ hab.1) (small _ hab.2) hcap
      refine ⟨R ×ˢ X,product_subset_product (Subset.refl _) hx,?_,?_⟩
      · change (R ×ˢ S).card ≤ _
        rw [card_product,card_product,mul_left_comm]
        exact Nat.mul_le_mul_left _ hhit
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
end LocalError.DP
