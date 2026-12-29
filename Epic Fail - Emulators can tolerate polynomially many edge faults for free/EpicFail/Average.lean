import EpicFail.Boundary
namespace EpicFail.Odd
variable {V : Type} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {i j f k h C : ℕ}

/-- Convert the mean degree d = 2M/n to a branching factor q ≥ d/16.
The first case pays the linear term. In the second case the very same q
supplies both the path count and the conditional density comparison. -/
theorem mean_branch (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (sparse : ∀ e ∈ H, (partners B e).card ≤ f) (hn : 0 < Fintype.card V) (h : ℕ) :
    let n := Fintype.card V
    H.card < 4*n*((2*f+2)*(h+1)) ∨
    ∃ q : ℕ, 0 < q ∧ 2*H.card ≤ 16*n*q ∧
      (∃ P : Sym2 V → Finset (List V × List V),
        (∀ e ∈ H, ∀ p ∈ P e, SCUM H r B h (Three.ends e).1 (Three.ends e).2 p.1 p.2) ∧
        n*q^(2*h+1) ≤ ∑ e ∈ H, (P e).card) ∧
      ∀ A, Covers H r B h A → q^(2*h+1) ≤ 4*n ∨ q^(2*(2*h+1)) ≤ 64*A.card := by
  let n := Fintype.card V
  let q := H.card / (4*n)
  have pos : 0 < 4*n := by unfold n; omega
  apply or_iff_not_imp_left.mpr
  intro big
  have floor : (2*f+2)*(h+1) ≤ q := (Nat.le_div_iff_mul_le pos).mpr
    (by rw [mul_comm]; exact le_of_not_gt big)
  have hq : 0 < q := (by positivity : 0 < (2*f+2)*(h+1)).trans_le floor
  have hd : 2*n*(2*q) ≤ H.card := by
    rw [show 2*n*(2*q) = 4*n*q by ring]
    exact Nat.mul_div_le _ _
  have cap : 2*f+2+(2*f+2)*h+q ≤ 2*q := by rw [Nat.mul_succ] at floor; omega
  have up : H.card < 4*n*(q+1) := Nat.lt_mul_div_succ _ pos
  refine ⟨q,hq,?_,?_,fun _ cover => lemma_four_seven simple hi sparse hd cap hn cover⟩
  · have b := up.le.trans (Nat.mul_le_mul_left _ (show q+1 ≤ 2*q by omega))
    exact (Nat.mul_le_mul_left 2 b).trans (by unfold n; apply le_of_eq; ring)
  · obtain ⟨P,good,le⟩ := counting simple hi sparse hd cap
    refine ⟨P,good,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [pow_succ',← mul_assoc,← mul_assoc]
    have low : 2*n*q ≤ H.card :=
      (Nat.mul_le_mul_left _ (show q ≤ 2*q by omega)).trans hd
    exact (Nat.mul_le_mul_right _ low).trans le

/-- Lemma 6.3 with the actual average-degree comparison in §4.1.
Clear n^j with j = L₂−1. The constant tracks *all* dependence on j. -/
theorem mean_legs (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r k B) (sparse : ∀ a ∈ H, (partners B a).card ≤ f)
    (reg : ∀ u, Fintype.card V*(incident H u).card ≤ C*(2*H.card))
    (u x : V) (len : 2*i+1 ≤ k) (j : ℕ) :
    ∃ S : Finset (List V × List V),
      S.card*(Fintype.card V)^j ≤
        (i+1)*((k+1)*4)^i*C^j*(max 1 f)^i*(2*H.card)^j ∧
      ∀ l t, Diverge H B u x i (j+1) l t → (l,t) ∈ S := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨u⟩
  let D := C*(2*H.card) / n
  have deg : ∀ y, (incident H y).card ≤ D := fun y =>
    (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm]; exact reg y)
  obtain ⟨S,cap,all⟩ := leg_count simple hi hd sparse deg u x len j
  refine ⟨S,?_,all⟩
  have a : (f+1)*((k+1)*2) ≤ max 1 f*((k+1)*4) := by
    exact (Nat.mul_le_mul_right _ (show f+1 ≤ 2*max 1 f by omega)).trans (by apply le_of_eq; ring)
  have b : D*n ≤ C*(2*H.card) := Nat.div_mul_le_self _ _
  calc
    _ ≤ (i+1)*((f+1)*((k+1)*2))^i*D^j*n^j := Nat.mul_le_mul_right _ cap
    _ = (i+1)*((f+1)*((k+1)*2))^i*(D*n)^j := by rw [mul_pow D n,mul_assoc]
    _ ≤ (i+1)*(max 1 f*((k+1)*4))^i*(C*(2*H.card))^j :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)) (Nat.pow_le_pow_left b _)
    _ = _ := by simp only [mul_pow]; ring

/-- At zero faults a single edge is already regular on its two endpoints.
It satisfies every cycle test but has no simple three-edge path. -/
theorem zero_count :
    let J : Edges Bool := {s(false,true)}
    Double J (fun _ => 0) 3 ∅ ∧ (∀ u, (incident J u).card = 1) ∧
      ∀ u v l t, ¬ SCUM J (fun _ => 0) ∅ 1 u v l t := by
  let J : Edges Bool := {s(false,true)}
  refine ⟨⟨by simp,?_⟩,by decide,?_⟩
  · intro P sub cy
    have low := cy.min_size.trans (Finset.card_le_card sub)
    exact (by decide : ¬ 3 ≤ J.card) low |>.elim
  · intro u v l t p
    cases l with
    | nil => exact (by decide : ([] : List Bool).length ≠ 1) p.left
    | cons a l => exact (lt_irrefl 0) (p.earlier s(u,a) (by simp [edges])).2

end EpicFail.Odd
