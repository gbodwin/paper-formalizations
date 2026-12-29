import CompleteHex
/-! Lines 203–219. The rejected construction on exactly one copy of the blanks. -/
namespace Steal.OneCopy
abbrev Spot (X : Type) := Bool ⊕ X
variable {X : Type} {F : Bool → Goal X} {c t : Bool} {A B : Hand X}
def objective (F : Bool → Goal X) (H : Hand (Spot X)) :=
  (H (.inl true) ∧ H (.inl false)) ∨ ∃ z, H (.inl z) ∧ F z (fun x => H (.inr x))
def withRole (c : Bool) (A : Hand X) : Hand (Spot X)
| .inl z => z = c
| .inr i => A i

theorem owns (F : Bool → Goal X) (c : Bool) (A : Hand X) :
    objective F (withRole c A) ↔ F c A := by
  cases c <;> simp [objective,withRole]
theorem start (c : Bool) :
    (put nil (.inl c) : Hand (Spot X)) = withRole c nil := by
  funext i; cases i <;> simp [put,nil,withRole]
theorem place (c : Bool) (A : Hand X) (i : X) :
    put (withRole c A) (.inr i) = withRole c (put A i) := by
  funext j; cases j <;> simp [put,withRole]
theorem available {i : Spot X} (h : Free (withRole c A) (withRole (!c) B) i) :
    ∃ j, i = .inr j ∧ Free A B j := by
  cases i with
  | inl z => cases c <;> cases z <;> simp [Free,withRole] at h
  | inr j => exact ⟨j,rfl,h⟩

theorem lift (h : Force (F c) (F (!c)) t A B) :
    Force (objective F) (objective F) t (withRole c A) (withRole (!c) B) := by
  induction h with
  | done r b => exact .done ((owns _ _ _).mpr r) (fun w => b ((owns _ _ _).mp w))
  | @play A B i n f _ ih =>
    rw [← place] at ih
    exact .play (fun w => n ((owns _ _ _).mp w)) (i:=.inr i) f ih
  | @wait A B n live _ ih =>
    obtain ⟨x,u⟩ := live
    refine .wait (fun w => n ((owns _ _ _).mp w)) ⟨.inr x,u⟩ ?_
    intro j hj
    have q : Free (withRole c A) (withRole (!c) B) j := ⟨hj.2,hj.1⟩
    obtain ⟨y,rfl,l⟩ := available q
    rw [place]
    exact ih y ⟨l.2,l.1⟩

theorem project {U V : Hand (Spot X)} (h : Force (objective F) (objective F) t U V)
    (a : U = withRole c A) (b : V = withRole (!c) B) : Force (F c) (F (!c)) t A B := by
  induction h generalizing A B with
  | done w n =>
    subst_vars
    exact .done ((owns _ _ _).mp w) (fun h => n ((owns _ _ _).mpr h))
  | @play U V i n f _ ih =>
    subst U V
    obtain ⟨j,rfl,v⟩ := available f
    exact .play (fun h => n ((owns _ _ _).mpr h)) v (ih (place _ _ j) rfl)
  | @wait U V n live _ ih =>
    subst U V
    obtain ⟨j,f⟩ := live
    have g : Free (withRole c A) (withRole (!c) B) j := ⟨f.2,f.1⟩
    obtain ⟨x,_,v⟩ := available g
    exact .wait (fun h => n ((owns _ _ _).mpr h)) ⟨x,v.2,v.1⟩
      (fun i l => ih (.inr i) l rfl (place _ _ _))

theorem bypass (F : Bool → Goal X) (c : Bool) (i : X) :
    Force (objective F) (objective F) true (withRole c nil) (put nil (.inr i)) := by
  have n : ¬ objective F (put nil (.inr i)) := by simp [objective,put,nil]
  have f : Free (withRole c nil) (put nil (.inr i)) (.inl (!c)) := by
    cases c <;> simp [Free,put,nil,withRole]
  exact .play n f (.done (.inl (by cases c <;> simp [put,withRole])) n)

theorem token (safe : F c nil → ¬ F (!c) nil) :
    Winning (objective F) (.inl c) ↔ Force (F c) (F (!c)) true nil nil := by
  rw [Winning,start]
  constructor
  · intro h
    cases h with
    | done w _ =>
      have u := (owns _ _ _).mp w
      exact .done u (safe u)
    | wait _ _ next =>
      have w := next (.inl (!c)) (by cases c <;> simp [Free,nil,withRole])
      rw [start] at w
      exact project w rfl rfl
  · intro h
    refine .wait (by simp [objective,nil]) ⟨.inl (!c),by cases c <;> simp [Free,nil,withRole]⟩ ?_
    rintro (z|i) f
    · have e : z = !c := by cases z <;> cases c <;> simp_all [Free,withRole]
      subst z; rw [start]; exact lift h
    · exact bypass _ _ _

theorem dual (d : Dual (F true) (F false)) : Dual (objective F) (objective F) := by
  intro H
  have a := d (fun x => H (.inr x))
  have b := d.rev (fun x => H (.inr x))
  simp only [objective,Bool.exists_bool]
  grind

theorem tokenHex {n : Nat} (pos : 0 < n) (Q : Hex.Board n) (z : Bool) :
    Winning (objective (Hex.win Q)) (.inl z) ↔
      Force (Hex.win Q z) (Hex.win Q (!z)) true nil nil := by
  have d := Hex.winDual Hex.Parity.crossing Q pos
  apply token
  have s : Sep (nil : Hand (Hex.Blank Q)) nil := by simp [Sep,nil]
  cases z
  · exact exclusive d.rev (Hex.winUp Q true) s
  · exact exclusive d (Hex.winUp Q false) s

theorem both {n : Nat} (pos : 0 < n) (Q : Hex.Board n)
    (turn : ∀ z, Force (Hex.win Q z) (Hex.win Q (!z)) true nil nil) :
    ∀ z, Best (objective (Hex.win Q)) (.inl z) := by
  intro z
  have w := (tokenHex pos Q z).mpr (turn z)
  exact (best_iff ⟨_,w⟩ _).mpr w

def one (v : Option Bool) : Hex.Board 1 := fun _ => v
theorem blankNext (z : Bool) :
    Force (Hex.win (one none) z) (Hex.win (one none) (!z)) true nil nil := by
  let i : Hex.Blank (one none) := ⟨(0,0),rfl⟩
  have n : ¬ Hex.win (one none) (!z) nil := by
    rintro ⟨x,_,p⟩
    cases p with
    | first _ m | step _ _ m => exact m
  refine .play (i:=i) n (by simp [Free,nil]) (.done ⟨(0,0),?_,.first ?_ ?_⟩ n)
  · cases z <;> rfl
  · cases z <;> rfl
  · exact Or.inl rfl

theorem ambiguity :
    Hex.decision (one none) ∧ (∀ z, Best (objective (Hex.win (one none))) (.inl z)) ∧
    ¬ Hex.decision (one (some false)) ∧
    Best (objective (Hex.win (one (some false)))) (.inl false) := by
  have b : Hex.win (one (some false)) false nil := ⟨(0,0),rfl,.first rfl rfl⟩
  have d := Hex.winDual Hex.Parity.crossing (one (some false)) (by decide)
  have n := exclusive d.rev (Hex.winUp _ true) (B:=nil) (by simp [Sep,nil]) b
  have w := (tokenHex (by decide) (one (some false)) false).mpr (.done b n)
  exact ⟨blankNext true,both (by decide) _ blankNext,fun h => h.clear b,(best_iff ⟨_,w⟩ _).mpr w⟩
end Steal.OneCopy
