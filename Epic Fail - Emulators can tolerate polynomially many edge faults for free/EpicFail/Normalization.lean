import EpicFail.Support

noncomputable section
namespace EpicFail.Odd
variable {V : Type} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {k f : ℕ}

/-- Dense-regime repair of A.1. All degrees are between 1/24 and 1
times the original average, with an explicit edge retention guarantee. -/
theorem normalization (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r k B) (hb : B.card ≤ f*H.card) (hn : 0 < Fintype.card V)
    (dense : Fintype.card V ≤ H.card) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W)
      (G : Edges W) (ρ : Sym2 W → ℕ) (A : Blocks W),
      Fintype.card V ≤ 8*Fintype.card W ∧ Fintype.card W ≤ 3*Fintype.card V ∧
      H.card ≤ 4*G.card ∧ G.card ≤ H.card ∧
      (∀ x, s(x,x) ∉ G) ∧ Set.InjOn ρ (G : Set _) ∧ Double G ρ k A ∧
      (∀ e ∈ G, (partners A e).card ≤ 2*f) ∧
      ∀ x, H.card ≤ 12*Fintype.card V*(incident G x).card ∧
        Fintype.card V*(incident G x).card ≤ 2*H.card := by
  classical
  let n := Fintype.card V
  let D := H.card / n + 1
  let d := H.card / (12*n)
  have lo : H.card < n*D := Nat.lt_mul_div_succ _ hn
  have up : n*D ≤ 2*H.card := by
    have aux := Nat.mul_div_le H.card n
    unfold D; rw [Nat.mul_succ]
    change n ≤ H.card at dense
    omega
  obtain ⟨J,sub,A,db,pr,half⟩ := two_partners hd hb
  obtain ⟨small,E,r',B',eq,se,inj,db',pr',deg⟩ := split_graph
    (fun x hx => simple x (sub hx)) (fun _ ha _ hb => hi (sub ha) (sub hb))
    db pr (Nat.succ_pos _ : 0 < D) ((Finset.card_le_card sub).trans lo.le)
  let F := cores E (fun _ => 0) d
  have sf : F ⊆ E := Finset.filter_subset _ _
  have few : (vertices E).card ≤ 3*n := (Finset.card_le_univ _).trans small
  have lin : 4*((vertices E).card*d) ≤ H.card := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : 4*(vertices E).card ≤ 12*n)).trans
      (Nat.mul_div_le _ _)
  have remain : H.card ≤ 4*F.card := by
    have le : E.card ≤ F.card + (vertices E).card*d := retained (fun _ => 0) d E
    omega
  have low : F.card ≤ H.card := (Finset.card_le_card sf).trans (by
    rw [eq]; exact Finset.card_le_card sub)
  have upper : ∀ x, (incident F x).card ≤ D := fun x =>
    (Finset.card_le_card (Finset.filter_subset_filter _ sf)).trans (deg x)
  have many : n ≤ 8*(vertices F).card := by
    apply Nat.le_of_mul_le_mul_right _ (hn.trans_le dense)
    calc
      n * H.card ≤ n * (4*((vertices F).card*D)) :=
        Nat.mul_le_mul_left _ (remain.trans (Nat.mul_le_mul_left _ (via_incidence upper)))
      _ = 4*(vertices F).card*(n*D) := by ring
      _ ≤ 4*(vertices F).card*(2*H.card) := Nat.mul_le_mul_left _ up
      _ = _ := by ring
  have hv : (vertices F).Nonempty := Finset.card_pos.mp (by unfold n at many; omega)
  obtain ⟨G,ρ,P,sz,sg,ig,dg,pg,eqdeg⟩ := support_graph
    (fun x hx => se x (sf hx)) (fun _ ha _ hb => inj (sf ha) (sf hb)) (trim_double db' sf)
    (fun a ha => (Finset.card_le_card (trim_subset _ _ _)).trans (pr' a (sf ha))) hv
  refine ⟨↥(vertices F),inferInstance,inferInstance,G,ρ,P,?_,?_,by rw [sz]; exact remain,
    by rw [sz]; exact low,sg,ig,dg,pg,?_⟩
  · rw [Fintype.card_coe]; exact many
  · rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans small
  intro x
  rw [eqdeg]
  have large : d < (incident F x.val).card := dense_final E d _ x.property
  have le : H.card < 12*n*(d+1) := Nat.lt_mul_div_succ _ (by unfold n; omega : 0 < 12*n)
  exact ⟨le.le.trans (Nat.mul_le_mul_left _ large),(Nat.mul_le_mul_left _ (upper _)).trans up⟩

end EpicFail.Odd
