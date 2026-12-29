import PolynomialVFT.FiniteCover

noncomputable section
namespace PolynomialVFT.Interval
open Range52 Conditional Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {q A B D M : ℕ}

/-- A single interface for the two evaluators. A/B is the collision factor. -/
def Family (rank : V ≃ Fin (Fintype.card V)) (q A B M : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (h : I → V → ZMod q),
    0 < Fintype.card I ∧ Fintype.card I ≤ M ∧ Function.Injective h ∧
    (∀ x y, x ≠ y → B*(q*count (fun i => h i x = h i y)) ≤ A*Fintype.card I) ∧
    (∀ i y, q*count (fun x => h i x = y) ≤ 6*Fintype.card V) ∧
    ∀ i, Rapid rank q (h i) ∨
      ∃ t : Packet, t.1 < M ∧ t.2.length = bits q (Fintype.card V) ∧
        (∀ a ∈ t.2, a < q) ∧
        ∀ x, Conditional.decode q t (rank x).val = ((h i x).val,7*t.2.length+36)

theorem supply {rank : V ≃ Fin (Fintype.card V)} {K : ℕ}
    (h : Supply rank q D K) (ha : B*D ≤ A) (hm : K ≤ M) : Family rank q A B M := by
  obtain ⟨I,t,H,hp,hs,hi,hc,hb,he⟩ := h
  refine ⟨I,t,H,hp,hs.trans hm,hi,?_,hb,fun i => Or.inl (he i)⟩
  intro x y hxy
  refine (Nat.mul_le_mul_left B (hc x y hxy)).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ha

theorem small (rank : V ≃ Fin (Fintype.card V)) (hq : 2 ≤ q)
    (hn : q ≤ Fintype.card V) (hs : q ≤ 2^71)
    (ha : B*Nat.clog q (Fintype.card V) ≤ A) :
    Family rank q A B (568*q) := by
  by_cases ht : q ≤ 4
  · exact supply (tiny rank hq ht hn) ha (by omega)
  let n := Fintype.card V
  let P := prepare q n
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hg,hm,_⟩ := automatic (by omega) hn
  have hl : P.length ≤ 568*q :=
    hm.trans (Nat.mul_le_mul_right _ (by have := Nat.clog_le_of_le_pow hs; omega))
  let f (i : Fin P.length) (x : Fin n) := (Conditional.decode q P[i] x.val).1
  let H (i : Fin P.length) (x : V) : ZMod q := ↑(f i (rank x))
  have he (i : Fin P.length) (x : V) : (H i x).val = f i (rank x) :=
    ZMod.val_natCast_of_lt ((hg.1.2.2.1 i).2.2.2 (rank x)).1
  refine ⟨Fin P.length,_,H,by rw [Fintype.card_fin]; exact hg.2.1,
    by rw [Fintype.card_fin]; exact hl,?_,?_,?_,?_⟩
  · intro i j hij
    apply hg.1.2.1
    funext x
    have hw := congrArg ZMod.val (congrFun hij (rank.symm x))
    rw [he,he,rank.apply_symm_apply] at hw
    exact hw
  · intro x y hxy
    have hv : count (fun i => H i x = H i y) ≤ count (fun i => f i (rank x) = f i (rank y)) :=
      count_mono (fun i hi => by rw [← he,← he,hi])
    rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_left B ((Nat.mul_le_mul_left q hv).trans
      (hg.2.2.1 _ _ (rank.injective.ne hxy)))).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ha
  · intro i y
    have hv : count (fun x => H i x = y) ≤ count (fun z => f i z = y.val) := by
      rw [count_def,count_def]
      apply card_le_card_of_injOn rank
      · intro x hx
        have hx' : H i x = y := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_univ _,show f i (rank x) = y.val by rw [← he,hx']⟩
      · exact rank.injective.injOn
    refine (Nat.mul_le_mul_left q (hv.trans (hg.1.2.2.2.2 i y.val))).trans ?_
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le (Fintype.card V-1) q
    omega
  · intro i
    obtain ⟨h1,h2,h3,h4⟩ := hg.1.2.2.1 i
    change P[i].1 = i.val at h1
    change P[i].2.length = bits q n at h2
    refine Or.inr ⟨P[i],h1 ▸ i.isLt.trans_le hl,h2,h3,?_⟩
    intro x
    rw [he,h2]
    exact Prod.ext rfl (h4 (rank x)).2

end PolynomialVFT.Interval
