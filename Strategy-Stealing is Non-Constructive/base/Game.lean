import Init
namespace Steal
variable {X : Type}
abbrev Hand (X : Type) := X → Prop
abbrev Goal (X : Type) := Hand X → Prop
def nil : Hand X := fun _ => False
def put (A : Hand X) (i : X) : Hand X := fun j => j = i ∨ A j
def Free (A B : Hand X) (i : X) := ¬ A i ∧ ¬ B i
def Sep (A B : Hand X) := ∀ i, A i → ¬ B i
def Sub (A B : Hand X) := ∀ i, A i → B i
def Up (W : Goal X) := ∀ ⦃A B⦄, Sub A B → W A → W B
def Dual (W V : Goal X) := ∀ A, W A ↔ ¬ V (fun i => ¬ A i)
def Covers (xs : List X) := ∀ x, x ∈ xs

variable {W V : Goal X} {A B : Hand X} {t : Bool} {i : X}
theorem Sep.rev (s : Sep A B) : Sep B A := fun x b a => s x a b
theorem Sep.step (s : Sep A B) (f : Free A B i) : Sep (put A i) B := by
  rintro j (rfl|a)
  · exact f.2
  · exact s _ a

theorem Dual.rev (d : Dual W V) : Dual V W := by
  intro A
  rw [d]
  simp

theorem exclusive (d : Dual W V) (v : Up V) (s : Sep A B) (a : W A) : ¬ V B :=
  fun b => (d A).mp a (v s.rev b)

/-- true means our turn. A proof is a finite winning strategy tree.
    Already winning positions need no further moves. -/
inductive Force (W V : Goal X) : Bool → Hand X → Hand X → Prop
| done {t : Bool} {A B : Hand X} : W A → ¬ V B → Force W V t A B
| play {A B : Hand X} {i : X} : ¬ V B → Free A B i → Force W V false (put A i) B → Force W V true A B
| wait {A B : Hand X} : ¬ V B → (∃ i, Free B A i) →
    (∀ i, Free B A i → Force W V true A (put B i)) → Force W V false A B

theorem Force.clear (h : Force W V t A B) : ¬ V B := by cases h <;> assumption

theorem shorter (xs : List X) (m : i ∈ xs) [DecidableEq X] :
    (xs.erase i).length < xs.length := by
  rw [List.length_erase_of_mem m]
  have := List.length_pos_of_mem m
  omega

theorem determined (xs : List X) (c : Covers xs) (w : Up W) (v : Up V)
    (d : Dual W V) (s : Sep A B) :
    Force W V true A B ∨ Force V W false B A := by
  classical
  suffices ∀ n (ys : List X), ys.length ≤ n → ∀ (R S : Goal X), Up R → Up S →
      Dual R S → ∀ C D, Sep C D → (∀ i, Free C D i → i ∈ ys) →
      Force R S true C D ∨ Force S R false D C from
    this _ xs (Nat.le_refl _) W V w v d A B s (fun i _ => c i)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys le R S r u e C D sep left
    by_cases a : R C
    · exact .inl (.done a (exclusive e u sep a))
    by_cases b : S D
    · exact .inr (.done b a)
    have live : ∃ i, Free C D i := by
      apply Classical.byContradiction
      intro no
      apply a
      apply (e C).mpr
      intro win
      apply b
      apply u _ win
      intro i hi
      exact Classical.byContradiction fun nd => no ⟨i,hi,nd⟩
    apply Classical.or_iff_not_imp_left.mpr
    intro lose
    refine .wait a live ?_
    intro i f
    have g : Free C D i := f
    have lt := Nat.lt_of_lt_of_le (shorter ys (left i g)) le
    refine (ih _ lt _ (Nat.le_refl _) S R u r e.rev _ _ (sep.step g).rev ?_).resolve_right
      (fun h => lose (.play b g h))
    intro j hj
    exact (List.mem_erase_of_ne (show j ≠ i from fun eq => hj.2 (.inl eq))).mpr
      (left j ⟨fun h => hj.2 (.inr h),hj.1⟩)

/-- A waiting position, or one that can be restored in one move. -/
abbrev Inv (X : Type) := Hand X → Hand X → Prop
def Ready (D : Inv X) (A B : Hand X) :=
  D A B ∨ ∃ i, Free A B i ∧ D (put A i) B
structure Defense (D : Inv X) (V : Goal X) : Prop where
  safe : ∀ ⦃A B⦄, D A B → ¬ V B
  extra : ∀ ⦃A B⦄, D A B → ∀ i, D (put A i) B
  step : ∀ ⦃A B⦄, D A B → ∀ i, Free B A i → Ready D A (put B i)

variable {D : Inv X}
theorem Defense.blocks (q : Defense D V) (enemy : Force V W t B A) :
    (if t then D A B else Ready D A B) → False := by
  induction enemy with
  | @done t B A h _ =>
    cases t <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rintro (d|⟨_,_,d⟩) <;> exact q.safe d h
    · exact fun d => q.safe d h
  | play _ f _ ih => exact fun d => ih (q.step d _ f)
  | wait _ live _ ih =>
    change Ready _ _ _ → _
    rintro (d|⟨i,f,d⟩)
    · obtain ⟨i,f⟩ := live
      exact ih i f (q.extra d i)
    · exact ih i f d

/-- The virtual hand may trail behind the actual hand. -/
def Hold (W V : Goal X) (A B : Hand X) :=
  ∃ C, Sub C A ∧ Sep C B ∧ Force W V false C B

theorem ready_of_force (h : Force W V true A B) {C : Hand X} (sub : Sub A C) (sep : Sep A B) :
    Ready (Hold W V) C B := by
  cases h with
  | done a b => exact .inl ⟨A,sub,sep,.done a b⟩
  | @play _ _ i _ f next =>
    by_cases ci : C i
    · left
      refine ⟨_,?_,sep.step f,next⟩
      rintro j (rfl|a)
      · exact ci
      · exact sub j a
    · right
      refine ⟨i,⟨ci,f.2⟩,_,?_,sep.step f,next⟩
      rintro j (e|a)
      · exact .inl e
      · exact .inr (sub j a)

theorem holdDefense (v : Up V) (d : Dual W V) : Defense (Hold W V) V where
  safe := by rintro A B ⟨C,_,_,h⟩; exact h.clear
  extra := by rintro A B ⟨C,s,sep,h⟩ i; exact ⟨C,fun j a => .inr (s j a),sep,h⟩
  step := by
    rintro A B ⟨C,s,sep,h⟩ i f
    have g : Free B C i := ⟨f.1,fun a => f.2 (s i a)⟩
    cases h with
    | wait _ _ next => exact ready_of_force (next i g) s (sep.rev.step g).rev
    | done a b =>
      -- A terminal virtual win can be extended on disjoint hands only.
      exact .inl ⟨C,s,(sep.rev.step g).rev,.done a (by
        intro z
        apply (d C).mp a
        apply v _ z
        rintro j (rfl|bj)
        · exact g.2
        · exact sep.rev j bj)⟩
end Steal
