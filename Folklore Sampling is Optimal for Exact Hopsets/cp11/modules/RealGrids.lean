import Decode
namespace BH.Source
open BH.Sample Finset
open Classical

noncomputable def grid4 (M C : ℕ) (u : ℕ → ℝ) : Layers :=
  ⟨Row M,fun i p s => edge4 M C u i p s ((vertical u i p s)^2),
   fun i p s => (vertical u i p s)^2⟩

noncomputable def grid5 (R : ℕ) (x y : ℕ → ℝ) (u : ℕ → ℕ) : Layers :=
  ⟨Box R,fun i p s => edge5 R x y (u i) p s,fun _ _ _ => 0⟩

theorem nn4 (M C m : ℕ) (u : ℕ → ℝ) : Nonneg (net (grid4 M C u) m) := by
  intro a b w e
  rw [e.2.2.2.2.2]
  exact sq_nonneg _

theorem zero5 (R m : ℕ) (x y : ℕ → ℝ) (u : ℕ → ℕ) : ZeroNet (net (grid5 R x y u) m) :=
  fun _ _ _ e => e.2.2.2.2.2

theorem rigid4 {M C m : ℕ} {u : ℕ → ℝ} {P : ℕ → Point} (h : Geodesic4 M C m u P) :
    Rigid (net (grid4 M C u) m) m (node P) := by
  apply rigid_of_opt (c:=weight4 m u P)
  constructor
  · refine ⟨Nat.zero_le _,rfl,fun i _ => h.1.1 i,fun i _ => h.1.2 i,?_⟩
    simp [node,grid4,Nat.Ico_zero_eq_range,weight4,rise]
  intro Q d s last cheap
  have rq : Route4 M C m u Q :=
    ⟨fun i hi => s.2.2.1 i (Nat.zero_le _) hi,fun i hi => s.2.2.2.1 i (Nat.zero_le _) hi⟩
  have e : d = weight4 m u Q := by
    simpa [node,grid4,Nat.Ico_zero_eq_range,weight4,rise] using s.2.2.2.2
  rw [e] at cheap ⊢
  have same := h.2 Q rq s.2.1 last cheap
  refine ⟨le_of_eq (sum_congr rfl ?_),same⟩
  intro i hi
  have l := mem_range.mp hi
  unfold rise
  rw [same i l.le,same (i+1) l]

theorem rigid5 {R m : ℕ} {x y : ℕ → ℝ} {u : ℕ → ℕ} {P : ℕ → Point}
    (h : Unique5 R x y u m P) : Rigid (net (grid5 R x y u) m) m (node P) := by
  apply rigid_of_opt (c:=0)
  constructor
  · exact ⟨Nat.zero_le _,rfl,fun i _ => h.1.1 i,fun i _ => h.1.2 i,by simp [grid5]⟩
  intro Q d s last _
  have rq : Route5 R x y u m Q :=
    ⟨fun i hi => s.2.2.1 i (Nat.zero_le _) hi,fun i hi => s.2.2.2.1 i (Nat.zero_le _) hi⟩
  exact ⟨by simpa [grid5] using s.2.2.2.2.ge,h.2 Q rq s.2.1 last⟩

noncomputable def line (R : ℕ) := (Icc 1 R).image fun t : ℕ => (t:ℝ)
theorem line_card (R : ℕ) : (line R).card = R := by
  unfold line
  rw [card_image_of_injective _ (Nat.cast_injective (R:=ℝ)),Nat.card_Icc,Nat.add_sub_cancel]

theorem line_mem (R : ℕ) (x : ℝ) :
    x ∈ line R ↔ (∃ z : ℤ, x = z) ∧ 0 < x ∧ x ≤ R := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    exact ⟨⟨i,by simp⟩,by exact_mod_cast (show 0 < i by omega),by exact_mod_cast u⟩
  rintro ⟨⟨z,rfl⟩,l,u⟩
  have hl : (0:ℤ) < z := by exact_mod_cast l
  have hu : z ≤ (R:ℤ) := by exact_mod_cast u
  exact mem_image.mpr ⟨z.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,by
    exact_mod_cast (Int.toNat_of_nonneg hl.le)⟩

def Domain (A : Layers) (S : Finset Point) := ∀ p, A.valid p ↔ p ∈ S

theorem domain4 (M C : ℕ) (u : ℕ → ℝ) :
    ∃ S, Domain (grid4 M C u) S ∧ S.card = M := by
  refine ⟨{(0:ℝ)} ×ˢ line M,?_,by simp [line_card]⟩
  intro p
  simp only [grid4,Row,mem_product,mem_singleton,line_mem]
  constructor
  · rintro ⟨e,v,l,t⟩
    exact ⟨e,v,by linarith,t⟩
  rintro ⟨e,⟨z,hz⟩,l,t⟩
  rw [hz] at l
  have zpos : 0 < z := by exact_mod_cast l
  exact ⟨e,⟨z,hz⟩,by rw [hz];exact_mod_cast (show 1 ≤ z by omega),t⟩

theorem domain5 (R : ℕ) (x y : ℕ → ℝ) (u : ℕ → ℕ) :
    ∃ S, Domain (grid5 R x y u) S ∧ S.card = R^2 := by
  refine ⟨line R ×ˢ line R,?_,by simp [line_card,sq]⟩
  intro p
  simp only [grid5,Box,Lattice,mem_product,line_mem]
  tauto

end BH.Source
