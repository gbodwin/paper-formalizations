import Packed

namespace Steal.Family
variable {X : Type} {E F : Goal X}

/-- E describes the sets themselves. A hand wins by containing one. -/
def wins (E : Goal X) : Goal X := fun A => ∃ S, Sub S A ∧ E S

theorem up (E : Goal X) : Up (wins E) := by
  rintro S T sub ⟨Y,u,z⟩
  exact ⟨Y,fun i m => sub i (u i m),z⟩

/-- The printed one-way relabelling. q is the inverse of p. -/
structure Iso (E F : Goal X) where
  p : X → X
  q : X → X
  left : ∀ x, q (p x) = x
  right : ∀ x, p (q x) = x
  sets : ∀ S, E S ↔ F (fun x => S (q x))

namespace Iso
variable (e : Iso E F)
def image (A : Hand X) : Hand X := fun i => A (e.q i)
theorem pre (A : Hand X) : e.image (fun x => A (e.p x)) = A := by
  funext i; simp [image,e.right]

theorem forward (A : Hand X) : wins E A ↔ wins F (e.image A) := by
  constructor
  · rintro ⟨S,s,h⟩
    exact ⟨e.image S,fun i => s (e.q i),(e.sets S).mp h⟩
  · rintro ⟨S,s,h⟩
    refine ⟨fun i => S (e.p i),?_,(e.sets _).mpr ?_⟩
    · intro i hi
      simpa only [image,e.left] using s (e.p i) hi
    · change F (e.image (fun i => S (e.p i)))
      rwa [e.pre]

/-- The missing half of objective exchange, at the level of winning hands. -/
def reverseWins := ∀ A, wins F A ↔ wins E (e.image A)
theorem square_iff : e.reverseWins ↔
    ∀ A, wins E A ↔ wins E (e.image (e.image A)) := by
  constructor
  · exact fun h A => (e.forward A).trans (h _)
  · intro h A
    have g := (e.forward (fun x => A (e.p x))).symm.trans (h _)
    rwa [e.pre] at g

theorem involution (h : ∀ i, e.p (e.p i) = i) : e.reverseWins := by
  apply e.square_iff.mpr
  intro A
  have eq : e.image (e.image A) = A := by
    funext i
    have g : ∀ x, e.q x = e.p x := by
      intro x
      exact (h _).symm.trans (congrArg e.p (e.right x))
    simp only [image,g,h]
  rw [eq]

def exchange (h : e.reverseWins) : Exchange (wins E) (wins F) :=
  ⟨e.p,e.q,e.left,e.right,e.forward,h⟩

theorem repaired (h : e.reverseWins) : ¬ Force (wins F) (wins E) false nil nil :=
  corrected13 (up E) (e.exchange h)

theorem opening (h : e.reverseWins) (xs : List X) (c : Covers xs)
    (d : DrawFree (wins E) (wins F)) (start : ¬ wins E nil) :
    ∃ i, Force (wins E) (wins F) false (put nil i) nil := by
  have z := repairedDrawFree xs c (up E) (up F) (e.exchange h) d
    (fun f => start ((e.forward nil).mpr f))
  cases z with
  | done g _ => contradiction
  | play _ _ k => exact ⟨_,k⟩

end Iso
end Steal.Family

namespace Steal.Six
def printed : Family.Iso A.accept B.accept := ⟨p,fun x => p (p x),cycle,cycle,isomorphic⟩
theorem missing : ¬ printed.reverseWins := fun h => printed.repaired h secondWins
theorem failedAt :
    B.wins (put (put nil 0) 3) ∧ ¬ A.wins (printed.image (put (put nil 0) 3)) := by
  have eq : printed.image (put (put nil 0) 3) = put (put nil 0) 2 := by
    funext i
    have hx : ∀ i, (p (p i) = 3 ∨ p (p i) = 0) ↔ (i = 2 ∨ i = 0) := by decide
    simp [Family.Iso.image,printed,put,nil,hx]
  rw [eq,A,B,reaches,reaches,secondList]
  simp [covers,E,put,nil]
end Steal.Six
