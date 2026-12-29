import Intervals.Packet

noncomputable section
namespace PolynomialVFT.Universal
open Range52 Conditional Finset PolynomialVFT.Interval
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {q A B M K : ℕ}

theorem weaken {rank : V ≃ Fin (Fintype.card V)}
    (h : Family rank q A B K) (hle : K ≤ M) : Family rank q A B M := by
  obtain ⟨I,t,H,hp,hs,hi,hc,hb,he⟩ := h
  refine ⟨I,t,H,hp,hs.trans hle,hi,hc,hb,fun i => ?_⟩
  rcases he i with h|⟨a,ha,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,ha.trans_le hle,h⟩

/-- Adaptation of Interval.small keeping its actual logarithmic bound. -/
theorem packet (rank : V ≃ Fin (Fintype.card V)) (hq : 5 ≤ q)
    (hn : q ≤ Fintype.card V) (ha : B*Nat.clog q (Fintype.card V) ≤ A) :
    Family rank q A B (8*Nat.clog 2 q*q) := by
  let n := Fintype.card V
  let P := prepare q n
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hg,hm,_⟩ := automatic (by omega) hn
  have hl : P.length ≤ 8*Nat.clog 2 q*q := hm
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

end PolynomialVFT.Universal
