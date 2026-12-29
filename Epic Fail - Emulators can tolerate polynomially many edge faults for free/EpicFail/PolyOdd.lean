import EpicFail.Polynomial
namespace EpicFail.Odd

variable {V : Type} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {f h b : ℕ}

/-- Keep the dispersion coefficient inside the root. This gives an
explicit polynomial in h for the coefficient in the final edge bound. -/
theorem positive_poly (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (hb : B.card ≤ f*H.card)
    (hf : 1 ≤ f) (hh : 1 ≤ h)
    (budget : Budget (Fintype.card V) f (2*h+1) (h+1) b) :
    H.card ≤ polyFactor h * b := by
  obtain ⟨J,sub,le,partners⟩ := bounded_partners hb
  by_cases empty : J.card = 0
  · omega
  obtain ⟨e,_⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨(Three.ends e).1⟩
  let q := J.card / (12*n)
  have pos : 0 < 12*n := by omega
  have low : 12*n*q ≤ J.card := Nat.mul_div_le _ _
  have high : J.card < 12*n*(q+1) := Nat.lt_mul_div_succ _ pos
  by_cases cap : (8*f+2)*(h+1) ≤ q
  · have hq : 0 < q := (Nat.mul_pos (by omega) (by omega)).trans_le cap
    have hj : J.card ≤ n*(24*q) := by
      refine high.le.trans ((Nat.mul_le_mul_left (12*n) (show q+1 ≤ 2*q by omega)).trans ?_)
      apply le_of_eq; ring
    obtain ⟨size,E,ρ,β,eq,se,inj,db,pr,deg⟩ :=
      split_graph (fun x hx => simple x (sub hx)) (fun _ ha _ hb => hi (sub ha) (sub hb))
        (trim_double hd sub) (fun a ha => (Finset.card_le_card (trim_subset _ _ _)).trans
          (partners a ha)) (show 0 < 24*q by omega) hj
    let N := Fintype.card (Clone J (24*q))
    have minN : n ≤ N := clone_min J _
    have emin : 4*N*q ≤ E.card := by
      rw [eq]
      exact (Nat.mul_le_mul_right _ (show 4*N ≤ 12*n by unfold N n; omega)).trans low
    have emax : E.card ≤ 24*N*q := by
      rw [eq]
      exact hj.trans ((Nat.mul_le_mul_right _ minN).trans (by apply le_of_eq; ring))
    have met := general_dispersion hh _ E ρ β f q hf cap se inj db pr deg emin emax
    have core : 2*N*(2*q) ≤ E.card := by rw [show 2*N*(2*q) = 4*N*q by ring]; exact emin
    have arm : 2*(4*f)+2+(2*(4*f)+2)*h+q ≤ 2*q := by
      rw [show 2*(4*f)+2+(2*(4*f)+2)*h+q = (8*f+2)*(h+1)+q by ring]; omega
    obtain ⟨P,valid,lower⟩ := counting se inj pr core arm
    have upper := second_moment (E.sigma P) endpoints
    rw [Fintype.card_prod,← sq] at upper
    have disp : Dispersion N (2*h+1) h f (meetFactor h) E.card q (E.sigma P).card :=
      upper.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (met P valid) _))
    rw [← Finset.card_sigma] at lower
    have mid : N*q ≤ E.card :=
      (Nat.mul_le_mul_right _ (by omega : N ≤ 4*N)).trans emin
    have bound := tight_combine rfl (hn.trans_le minN) (by omega) hq mid lower disp
      (budget_scale (by omega) size budget)
    have big : E.card ≤ 24*(polyRoot h*(9*b)) := by
      rw [mul_assoc] at emax
      exact emax.trans (Nat.mul_le_mul_left _ bound)
    rw [eq] at big
    refine le.trans ((Nat.mul_le_mul_left _ big).trans ?_)
    unfold polyFactor
    rw [add_mul]
    exact le_trans (by apply le_of_eq; ring : 2*(24*(polyRoot h*(9*b))) ≤ 432*polyRoot h*b)
      (Nat.le_add_left _ _)
  · have nf : n*f ≤ b := budget.2.2.2
    have qs : q+1 ≤ 10*f*(h+1) :=
      (show q+1 ≤ (8*f+2)*(h+1) by omega).trans (Nat.mul_le_mul_right _ (by omega))
    calc
      H.card ≤ 2*J.card := le
      _ ≤ 2*(12*n*(10*f*(h+1))) := Nat.mul_le_mul_left _ (high.le.trans (Nat.mul_le_mul_left _ qs))
      _ = 240*(h+1)*(n*f) := by ring
      _ ≤ polyFactor h * b := Nat.mul_le_mul (Nat.le_add_right _ _) nf

theorem poly_sparsity (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (hb : B.card ≤ f*H.card)
    (budget : Budget (Fintype.card V) f (2*h+1) (h+1) b) :
    H.card ≤ polyFactor h * b := by
  have base := budget.1
  by_cases hz : h = 0
  · subst h
    simp only [Nat.mul_zero,zero_add,pow_one] at base
    exact (Two.simple_size H).trans (base.trans (Nat.le_mul_of_pos_left _ (show 0 < polyFactor _ by unfold polyFactor; omega)))
  by_cases hn : Fintype.card V = 0
  · exact (Two.simple_size H).trans (by simp [hn])
  have hh : 1 ≤ h := by omega
  by_cases hf : 1 ≤ f
  · exact positive_poly simple hi hd hb hf hh budget
  have small : Budget (Fintype.card V) 1 (2*h+1) (h+1) b := by
    simpa using free (k := 2*h+1) (m := h+1) (C := 1) (f := 1) (by omega)
      (by omega) le_rfl (by simp; omega) base
  exact positive_poly simple hi hd (hb.trans (Nat.mul_le_mul_right _ (by omega : f ≤ 1)))
    le_rfl hh small

theorem poly_emulator (E : Edges V) (w : Weight V) (simple : ∀ x, s(x,x) ∉ E)
    (budget : Budget (Fintype.card V) f (2*h+1) (h+1) b) :
    ∃ H ⊆ E, EFT E H w f (2*(2*h+1)-1) ∧ H.card ≤ polyFactor h * b := by
  obtain ⟨H,sub,eft,r,B,ho,hd,hb⟩ := greedy_certificate E w f (2*h+1) (by omega)
  exact ⟨H,sub,eft,poly_sparsity (fun x hx => simple x (sub hx)) ho.1 hd hb budget⟩

end EpicFail.Odd
