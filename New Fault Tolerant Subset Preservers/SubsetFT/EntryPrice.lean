import SubsetFT.HeadCount
namespace SubsetFT.Intersection
open Scale Review Select Std Overlap
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w W : Cost 7 A}
variable {q : V → V}

def upper (i : V) := i = 0 ∨ i = 1
def lower (i : V) := i = 3 ∨ i = 4
instance (i : V) : Decidable (upper i) := by unfold upper; infer_instance
instance (i : V) : Decidable (lower i) := by unfold lower; infer_instance

theorem regions (pos : Positive edge w) (proj : projects edge wt w) :
    let B := Below edge w 0 parent
    Next B 2 5 6 ∧ (fun i => ¬B 2 i) = upper ∧ side B 2 5 = lower ∧
    (∀ i : V, B 5 i ↔ i = 5 ∨ i = 6) := by
  rw [ancestors pos proj]
  refine ⟨?_,?_,?_,by decide⟩
  · unfold Next; decide
  · funext i; exact propext ((show ∀ j, ¬anc 2 j ↔ upper j by decide) i)
  · funext i
    exact propext ((show ∀ j, side anc 2 5 j ↔ lower j by unfold side; decide) i)

abbrev J (w : Cost 7 A) := Aux edge w 0 upper lower

theorem entries (pos : Positive edge w) (i : V) (oi : lower i) (u : V) (d : A) :
    Entry edge w 0 upper i u d ↔ u = 0 ∧ i = 4 ∧ d = w 0 4 := by
  have root : Best edge w 0 0 0 := ⟨.nil,fun _ r => r.ge pos⟩
  constructor
  · rintro ⟨hu,e,b,h,rfl⟩
    have only : ∀ i u, lower i → upper u → edge u i → u = 0 ∧ i = 4 := by decide
    obtain ⟨rfl,rfl⟩ := only i u oi hu e
    exact ⟨rfl,rfl,by rw [h.unique root,zero_add]⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨by decide,by decide,0,root,(zero_add _).symm⟩

theorem exactGraph (pos : Positive edge w) (price : Prices edge w 0 upper lower W) :
    (∀ i j, J w i j ↔ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 3 ∧ j = 4)) ∧
    (∀ i j, J w i j → edge i j ∧ W i j = w i j) ∧ Positive (J w) W := by
  have one := (entries pos 4 (by decide) 0 (w 0 4)).mpr ⟨rfl,rfl,rfl⟩
  have eq : W 0 4 = w 0 4 := by
    obtain ⟨u,h⟩ := (price.2 4 ⟨_,_,one⟩).1
    exact ((entries pos 4 (by decide) u _).mp h).2.2
  have same : ∀ i j, J w i j → edge i j ∧ W i j = w i j := by
    rintro i j ⟨oj,⟨oi,e⟩|⟨rfl,u,d,h⟩⟩
    · exact ⟨e,price.1 _ _ oi⟩
    obtain ⟨_,rfl,_⟩ := (entries pos j oj u d).mp h
    exact ⟨by decide,eq⟩
  refine ⟨?_,same,?_⟩
  · intro i j
    constructor
    · rintro ⟨oj,⟨oi,e⟩|⟨rfl,u,d,h⟩⟩
      · exact .inr ((show ∀ i j, lower i → lower j → edge i j →
          (i = 4 ∧ j = 3) ∨ (i = 3 ∧ j = 4) by decide) i j oi oj e)
      exact .inl ⟨rfl,((entries pos j oj u d).mp h).2.1⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨by decide,.inr ⟨rfl,_,_,one⟩⟩
    · exact ⟨by decide,.inl ⟨by decide,by decide⟩⟩
    exact ⟨by decide,.inl ⟨by decide,by decide⟩⟩
  intro i j h
  rw [(same i j h).2]
  exact pos (same i j h).1

end SubsetFT.Intersection
