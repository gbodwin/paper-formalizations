import EpicFail.Wrapup
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H J : Edges V} {B : Blocks V}
  {e : Sym2 V} {r : Sym2 V → ℕ} {k f d : ℕ}

theorem deleted_cost (H : Edges V) (B : Blocks V) (e : Sym2 V) :
    (trim (H.erase e) B).card + (partners B e).card ≤ B.card := by
  let R := B \ trim (H.erase e) B
  have sub : partners B e ⊆ R.image (fun p => if p.1 = e then p.2 else p.1) := by
    intro a ha
    rcases in_partners.mp ha with h|h
    · refine Finset.mem_image.mpr ⟨(e,a),Finset.mem_sdiff.mpr ⟨h,?_⟩,by simp⟩
      exact fun bad => (Finset.mem_erase.mp (Finset.mem_filter.mp bad).2.1).1 rfl
    · refine Finset.mem_image.mpr ⟨(a,e),Finset.mem_sdiff.mpr ⟨h,?_⟩,?_⟩
      · exact fun bad => (Finset.mem_erase.mp (Finset.mem_filter.mp bad).2.2).1 rfl
      · dsimp; split <;> simp_all
  have le : (partners B e).card ≤ R.card := (Finset.card_le_card sub).trans Finset.card_image_le
  unfold R at le
  have st : trim (H.erase e) B ⊆ B := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset st] at le
  have := Finset.card_le_card st
  omega

theorem repeated_trim (hd : Double H r k B) (d : ℕ) :
    ∃ J ⊆ H, ∃ A, Double J r k A ∧ (∀ a ∈ J, (partners A a).card ≤ d) ∧
      d*H.card ≤ d*J.card + B.card := by
  induction H using Finset.strongInductionOn generalizing B with
  | _ H ih =>
    by_cases sparse : ∀ e ∈ H, (partners B e).card ≤ d
    · exact ⟨H,Finset.Subset.refl _,B,hd,sparse,Nat.le_add_right _ _⟩
    push Not at sparse
    obtain ⟨e,he,lt⟩ := sparse
    obtain ⟨J,sub,A,db,ok,cap⟩ := ih _ (Finset.erase_ssubset he)
      (trim_double hd (Finset.erase_subset e H))
    refine ⟨J,sub.trans (Finset.erase_subset _ _),A,db,ok,?_⟩
    have cost := deleted_cost H B e
    have card : H.card = (H.erase e).card+1 := by
      rw [Finset.card_erase_of_mem he]
      have := Finset.card_pos.mpr ⟨e,he⟩
      omega
    rw [card,Nat.mul_succ]; omega

theorem two_partners (hd : Double H r k B) (hb : B.card ≤ f*H.card) :
    ∃ J ⊆ H, ∃ A, Double J r k A ∧ (∀ a ∈ J, (partners A a).card ≤ 2*f) ∧
      H.card ≤ 2*J.card := by
  by_cases hz : f = 0
  · obtain ⟨J,sub,size,pr⟩ := bounded_partners hb
    refine ⟨J,sub,trim J B,trim_double hd sub,?_,size⟩
    intro a ha
    exact (Finset.card_le_card (trim_subset _ _ _)).trans ((pr _ ha).trans (by simp [hz]))
  obtain ⟨J,sub,A,db,pr,cap⟩ := repeated_trim hd (2*f)
  refine ⟨J,sub,A,db,pr,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < f by omega)
  rw [← mul_assoc,mul_comm f 2]
  rw [mul_assoc 2 f H.card] at cap
  omega

theorem dense_final (H : Edges V) (d : ℕ) : Dense (cores H (fun _ => 0) d) d := by
  classical
  intro x hx
  obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨J,sub,heJ,_,hd⟩ := (Finset.mem_filter.mp he).2
  have sj : J ⊆ cores H (fun _ => 0) d := fun a ha =>
    Finset.mem_filter.mpr ⟨sub ha,J,sub,ha,fun _ _ => le_rfl,hd⟩
  exact (hd x (Finset.mem_biUnion.mpr ⟨_,heJ,hx⟩)).trans_le
    (Finset.card_le_card (Finset.filter_subset_filter _ sj))

theorem via_incidence (cap : ∀ x, (incident H x).card ≤ d) :
    H.card ≤ (vertices H).card * d := by
  have sub : H ⊆ (vertices H).biUnion (incident H) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact Finset.mem_biUnion.mpr ⟨x,
        Finset.mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr (by simp)⟩,
        Finset.mem_filter.mpr ⟨he,by simp⟩⟩
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => cap x))

end EpicFail.Odd
