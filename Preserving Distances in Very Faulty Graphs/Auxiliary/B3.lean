import Auxiliary.Prune
set_option synthInstance.maxSize 4096
namespace VeryFaulty.Unit.Appendix
namespace Exact
open Tangent Matching
def Floor (d n : ℕ) := d^2 ≤ n ∧ n < (d+1)^2

theorem shape {C U : Type} {h : ℕ} [Fintype C] [Fintype U]
    (M : Matching C (Tangent.Group h) U) (hk : 0 < Fintype.card C * h^7) :
    ∃ A : Core, A.n = 2*(Fintype.card U*h)+Fintype.card C*((h+1)*(2*h^2*(4*h^3))) ∧
      A.d = Fintype.card U*h ∧ A.Bip ∧ A.Hard 1 (Fintype.card C*h^7) ∧ Nonempty A.I := by
  classical
  let A : Core := ⟨V C U h,Label U h,X,Y,
    fun _ _ e => Sum.inl.inj (Sum.inl.inj e),fun _ _ e => Sum.inr.inj (Sum.inl.inj e),
    (by intro _ _ e; cases e),E M,h+2⟩
  have hard : A.Hard 1 (Fintype.card C*h^7) := inner M
  refine ⟨A,?_,?_,?_,hard,?_⟩
  · simp only [Core.n,A,V,Label,Point,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  · simp [Core.d,A,Label]
  · refine ⟨fun v => decide (level v % 2 = 0),?_⟩
    intro v w e
    have g := graded M ((mem M).mp e)
    simp only [ne_eq,decide_eq_decide]
    omega
  · obtain ⟨i,_⟩ := hard.2.2 ∅ (Finset.empty_subset _) (by simpa only [Finset.card_empty] using hk)
    exact ⟨i⟩

variable {p t n : ℕ}
theorem sizes (ht : 2^(40*p+4)+100 ≤ t) :
    let h := t^(10*p)
    let D := 40*p+4
    2*(2*((2*t)^D*h)+t^D*((h+1)*(2*h^2*(4*h^3)))) ≤ t^(100*p+11) ∧
    ((2*t)^D*h)^2 ≤ t^(100*p+11) := by
  dsimp only
  have nn := Nat.zero_le (2^(40*p+4))
  have hp : 0 < t := by omega
  have ub : (2*t)^(40*p+4) ≤ t^(40*p+5) := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (by omega : 2^(40*p+4) ≤ t)).trans (by rw [← pow_succ'])
  have a := Nat.mul_le_mul_right (t^(10*p)) ub
  have po (i : ℕ) (hi : i ≤ 100*p+10) : t^i ≤ t^(100*p+10) := Nat.pow_le_pow_right hp hi
  constructor
  · apply (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul_left _ a) le_rfl)).trans
    calc
      _ = 4*t^(50*p+5) + 16*t^(100*p+4) + 16*t^(90*p+4) := by ring
      _ ≤ 36*t^(100*p+10) := by
        have := po (50*p+5) (by omega); have := po (100*p+4) (by omega)
        have := po (90*p+4) (by omega); omega
      _ ≤ t*t^(100*p+10) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [← pow_succ']
  · apply (Nat.pow_le_pow_left a 2).trans
    rw [show (t^(40*p+5)*t^(10*p))^2 = t^(100*p+10) by ring]
    exact Nat.pow_le_pow_right hp (by omega)

theorem at_loss (hp : 0 < p) :
    ∃ N, ∀ n ≥ N, ∃ A : Core, A.n = n ∧ A.Exact ∧ Floor A.d n ∧
      n^(11*p-1) ≤ A.E.card^(10*p) := by
  let u := 2^(40*p+4) + 100 + 4*(100*p+11)
  refine ⟨u^(100*p+11),?_⟩
  have nn := Nat.zero_le (2^(40*p+4))
  intro n hn
  obtain ⟨t,ht,lo,hi⟩ := OracleFamily.choose_scale (by omega) (by unfold u; omega) hn
  have a : 40*p+5 ≤ t := by unfold u at ht; omega
  have b : 2^(40*p+4)+100 ≤ t := by unfold u at ht; omega
  have pos : 0 < t := by omega
  let h := t^(10*p)
  let D := 40*p+4
  have count : Fintype.card (Tangent.Group h) = h^4 := by
    simp only [Tangent.Group,Fintype.card_prod,Fintype.card_fin]; ring
  have size : (D*t^2+1)*Fintype.card (Tangent.Group h) < t^D := by rw [count]; exact Tangent.enough a
  obtain ⟨M⟩ := Matching.build _ size
  have hc : Fintype.card (Box D t) = t^D := by simp [Box]
  have hu : Fintype.card (Box D (2*t)) = (2*t)^D := by simp [Box]
  have hk : 0 < Fintype.card (Box D t)*h^7 := by rw [hc]; unfold h; positivity
  obtain ⟨A,hv,hd,bip,hard,⟨i⟩⟩ := shape M hk
  rw [hc,hu] at hv; rw [hu] at hd; rw [hc] at hard
  obtain ⟨sz,side⟩ := sizes b
  obtain ⟨d,le,gt⟩ := root n 2 (by decide)
  have dn : A.d ≤ d := by
    by_contra! bad
    rw [hd] at bad
    exact gt.not_ge ((Nat.pow_le_pow_left bad 2).trans (side.trans lo))
  have vn : 2*A.n ≤ n := by rw [hv]; exact sz.trans lo
  have hn16 : 16 ≤ n := (show 16 ≤ t by omega).trans ((Nat.le_pow (by omega)).trans lo)
  have rd := room le hn16
  obtain ⟨B,s,d',l,b'⟩ := A.resize hard i dn (by omega : A.n+2*d ≤ n)
  obtain ⟨G,v,w,ok,large⟩ := B.prune l (b' bip)
  refine ⟨G,v.trans s,ok,by rw [w,d']; exact ⟨le,gt⟩,?_⟩
  have e : t^(110*p+4) ≤ G.E.card := by apply le_trans _ large; unfold h D; exact le_of_eq (by ring)
  apply (Nat.pow_le_pow_left hi _).trans
  apply le_trans _ (Nat.pow_le_pow_left e _)
  apply powers pos
  have eq : 11*p-1+1 = 11*p := by omega
  nlinarith [congrArg (fun z => (100*p+12)*z) eq]
end Exact
end VeryFaulty.Unit.Appendix
