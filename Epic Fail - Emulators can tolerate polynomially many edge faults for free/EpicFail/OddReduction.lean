import EpicFail.Split
import EpicFail.Bridge
import EpicFail.Blocking

noncomputable section
namespace EpicFail.Odd
variable {V : Type} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {f h C b : ℕ}

def DispersionInput (h C : ℕ) : Prop :=
  ∀ (W : Type) [DecidableEq W] [Fintype W] (J : Edges W) (ρ : Sym2 W → ℕ) (β : Blocks W)
    (f q : ℕ), 1 ≤ f → (8*f+2)*(h+1) ≤ q →
    (∀ x, s(x,x) ∉ J) → Set.InjOn ρ (J : Set _) → Double J ρ (2*h+1) β →
    (∀ e ∈ J, (partners β e).card ≤ 4*f) → (∀ x, (incident J x).card ≤ 24*q) →
    4*Fintype.card W*q ≤ J.card → J.card ≤ 24*Fintype.card W*q →
    MeetBound J ρ β h f C q

def factor (h C : ℕ) := 240*(h+1)+288*C^2

theorem budget_scale {n N k m : ℕ} (hk : 1 ≤ k) (hn : N ≤ 3*n) (hb : Budget n f k m b) :
    Budget N f k m (9*b) := by
  have aux : ∀ a z l : ℕ, a ≤ 2*z → n^a*l ≤ b^z → N^a*l ≤ (9*b)^z := by
    intro a z l ha hl
    calc
      _ ≤ (3*n)^a*l := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
      _ = 3^a*(n^a*l) := by rw [mul_pow,mul_assoc]
      _ ≤ 3^(2*z)*b^z := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) hl
      _ = _ := by rw [pow_mul, mul_pow]; rfl
  obtain ⟨base,one,two,small⟩ := hb
  refine ⟨?_,aux _ _ _ (by omega) one,aux _ _ _ (by omega) two,?_⟩
  · simpa using aux (k+1) k 1 (by omega) (by simpa using base)
  · simpa using aux 1 1 f (by omega) (by simpa using small)

theorem clone_min (E : Edges V) (D : ℕ) : Fintype.card V ≤ Fintype.card (Clone E D) := by
  exact Fintype.card_le_of_injective (fun x => (⟨x,0⟩ : Clone E D))
    (fun _ _ eq => congrArg Sigma.fst eq)

/-- The full fractional exponent bound after reduction to a single bounded-degree
dispersion theorem. GeneralMeets.general_dispersion discharges this hypothesis. -/
theorem conditional_four_two (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (hb : B.card ≤ f*H.card)
    (hf : 1 ≤ f) (hh : 1 ≤ h) (hc : 24 ≤ C) (meet : DispersionInput h C)
    (budget : Budget (Fintype.card V) f (2*h+1) (h+1) b) :
    H.card ≤ factor h C * b := by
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
    have met := meet _ E ρ β f q hf cap se inj db pr deg emin emax
    have core : 2*N*(2*q) ≤ E.card := by rw [show 2*N*(2*q) = 4*N*q by ring]; exact emin
    have arm : 2*(4*f)+2+(2*(4*f)+2)*h+q ≤ 2*q := by
      rw [show 2*(4*f)+2+(2*(4*f)+2)*h+q = (8*f+2)*(h+1)+q by ring]; omega
    have up : E.card ≤ C*N*q := emax.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
    have bound := size_of_meets se inj pr core arm (hn.trans_le minN) hh (by omega : 0 < C)
      hq up (budget_scale (by omega) size budget) met
    rw [eq] at bound
    refine le.trans ((Nat.mul_le_mul_left _ bound).trans ?_)
    unfold factor
    rw [add_mul]
    exact le_trans (by apply le_of_eq; ring : 2*(C*(16*C)*(9*b)) ≤ 288*C^2*b)
      (Nat.le_add_left _ _)
  · have nf : n*f ≤ b := budget.2.2.2
    have qs : q+1 ≤ 10*f*(h+1) :=
      (show q+1 ≤ (8*f+2)*(h+1) by omega).trans (Nat.mul_le_mul_right _ (by omega))
    calc
      H.card ≤ 2*J.card := le
      _ ≤ 2*(12*n*(10*f*(h+1))) := Nat.mul_le_mul_left _ (high.le.trans (Nat.mul_le_mul_left _ qs))
      _ = 240*(h+1)*(n*f) := by ring
      _ ≤ factor h C * b := Nat.mul_le_mul (Nat.le_add_right _ _) nf

theorem conditional_one_four (E : Edges V) (w : Weight V) (simple : ∀ x, s(x,x) ∉ E)
    (hf : 1 ≤ f) (hh : 1 ≤ h) (hc : 24 ≤ C) (meet : DispersionInput h C)
    (budget : Budget (Fintype.card V) f (2*h+1) (h+1) b) :
    ∃ H ⊆ E, EFT E H w f (2*(2*h+1)-1) ∧ H.card ≤ factor h C * b := by
  obtain ⟨H,sub,eft,r,B,ho,hd,hb⟩ := greedy_certificate E w f (2*h+1) (by omega)
  exact ⟨H,sub,eft,conditional_four_two (fun x hx => simple x (sub hx)) ho.1 hd hb hf hh hc
    meet budget⟩

theorem conditional_one_five (E : Edges V) (w : Weight V) (simple : ∀ x, s(x,x) ∉ E)
    (hf : 1 ≤ f) (hh : 1 ≤ h) (hc : 24 ≤ C) (meet : DispersionInput h C)
    {K : ℕ} (hk : 1 ≤ K)
    (small : f^((2*h+1)*(h+1)) ≤ K^((2*h+1)*(h+1)) * Fintype.card V)
    (base : (Fintype.card V)^(2*h+2) ≤ b^(2*h+1)) :
    ∃ H ⊆ E, EFT E H w f (2*(2*h+1)-1) ∧ H.card ≤ factor h C * (K*b) :=
  conditional_one_four E w simple hf hh hc meet (free (by omega) (by omega) hk small base)

end EpicFail.Odd
