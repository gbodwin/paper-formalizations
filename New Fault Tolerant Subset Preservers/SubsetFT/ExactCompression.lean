import SubsetFT.ExactExpansion
namespace SubsetFT.Intersection
open Scale Review Select Std
variable {n : Nat} {r s x y z u v : Fin n} {G H : Rel n} {p q : Fin n → Fin n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w W : Cost n A}
variable {U O : Fin n → Prop}

variable {i j : Fin n} {a b : A} {l : Hit.V n}

omit [Scale A] in
theorem liftInside (price : Prices G w s U O W)
    (h : route (inside G O) w j i l b) : route (Aux G w s U O) W j i l b := by
  induction l generalizing i b with
  | nil => exact h
  | cons v l ih =>
    obtain ⟨e,d,r,rfl⟩ := h
    exact ⟨⟨e.2.2,.inl ⟨e.2.1,e.1⟩⟩,d,ih r,by rw [price.1 _ _ e.2.1]⟩

/-- Lines 509–514. The actual crossing is a minimizer. Its compression,
followed by the very same middle list, gives an optimal auxiliary path. -/
theorem compression (pos : Positive G w) (out : Out G (tree G p) w s)
    (price : Prices G w s (above (Below G w s p) x) O W)
    (off : ∀ v, O v → Below G w s p x v ∧ v ≠ x)
    (hu : ¬Below G w s p x u) (left : Best G w s u a) (e : G u i)
    (oi : O i) (mid : route (inside G O) w j i l b)
    (best : Best (cut G (.vertex x)) w s j (a+w u i+b)) :
    let U := above (Below G w s p) x
    let J := Aux G w s U O
    W s i = a + w u i ∧
    (∀ v d, Entry G w s U i v d → a+w u i ≤ d) ∧
    route J W j s (i::l) (a+w u i+b) ∧ Best J W s j (a+w u i+b) := by
  intro U J
  have us : ¬Below G w s p x s := fun h => hu (h.trans
    ⟨0,a,⟨.nil,fun _ f => f.ge pos⟩,out.2 left,by rw [zero_add]; exact left⟩)
  have ns : ¬ O s := fun h => us (off _ h).1
  have free (v : Fin n) (h : ¬Below G w s p x v ∨ O v) : v ≠ x := by
    rcases h with h|h
    · rintro rfl
      exact h (off _ oi).1.self
    exact (off _ h).2
  have low : ∀ d, Walk J W s j d → a+w u i+b ≤ d := by
    intro d walk
    obtain ⟨path,r⟩ := walk_to_list walk
    cases path with
    | nil =>
      obtain ⟨rfl,rfl⟩ := r
      exact best.2 .nil
    | cons v path =>
      obtain ⟨_,_,_,expanded,_⟩ := expansion pos out price
        (fun i h => (off i h).1) ns r
      exact best.2 ((list_to_walk expanded).mono
        (fun _ _ g => ⟨g.1,free _ g.2.1,free _ g.2.2⟩))
  have can : Entry G w s U i u (a+w u i) := ⟨hu,e,a,left,rfl⟩
  have h : route J W j s (i::l) (W s i+b) :=
    ⟨⟨oi,.inr ⟨rfl,u,_,can⟩⟩,b,liftInside price mid,rfl⟩
  have minimal := (price.2 i ⟨_,_,can⟩).2
  have eq := le_antisymm (minimal u _ can) ((shift _ _ _).mp (low _ (list_to_walk h)))
  rw [eq] at h
  refine ⟨eq,?_,h,list_to_walk h,low⟩
  rw [← eq]
  exact minimal

end SubsetFT.Intersection
