import OnlineReachabilityPreservers.TerminalCutDegree

/-! A terminal visit at nine can leave four, five or six further steps.
Choosing one of two entrance lengths suffices unless all four tests occur. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalNine
open Finset Detour TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {p : ℕ} {V : Type} [LinearOrder V] {rows kept : Fin p → List V}

inductive Test where
  | jump | four | short | six
  deriving DecidableEq

instance : Fintype Test where
  elems := {.jump, .four, .short, .six}
  complete := by intro x; cases x <;> simp

def window : Test → ℕ
  | .jump | .four => 2
  | .short | .six => 3

/-- An entrance whose river is at least R in the path order. -/
def Reach (rows : Fin p → List V) (t : ℕ) (v : V) (i R : Fin p) : Prop :=
  ∃ S, R ≤ S ∧ Possible rows t v i S

/-- The first comparison starts at v. Each subsequent arrival at v
is earlier than R, including the last one. -/
def Return (rows : Fin p → List V) (v : V) (i R : Fin p) (l : ℕ) : Prop :=
  ∃ y b, Before rows i v y ∧ Guarded rows (fun j x => x = v → j < R) y v b ∧
    (i :: b).Nodup ∧ b.length + 1 = l

def Event (rows : Fin p → List V) (i : Fin p) (v : V) : Test → Prop
  | .jump => ∃ R, Possible rows 3 v i R ∧ ¬ Reach rows 2 v i R
  | .four => ∃ R, Return rows v i R 4
  | .short => ∃ R, Possible rows 1 v i R
  | .six => ∃ R, Return rows v i R 6 ∧ ∃ S, R < S ∧ Possible rows 3 v i S

/-- A given test fails at every retained occurrence. Both endpoints
are tested against the same original rows. -/
def Missing (rows kept : Fin p → List V) (test : Test) : Prop :=
  ∀ ⦃i v⦄, v ∈ kept i → ¬ Event rows i v test

theorem arrival {i : Fin p} {v : V} {R : Fin p} {j l : ℕ} {test : Test}
    (bad : Missing rows kept test) (on : v ∈ kept i)
    (e : Possible rows j v i R)
    (hi : j + l ≤ 7) (lo : 4 ≤ l)
    (back : ∃ z, v ∈ kept z ∧ Return rows v z R l) :
    Reach rows (window test) v i R := by
  have easy (t : ℕ) (h : j ≤ t) : Reach rows t v i R := by
    obtain ⟨a,len,rest⟩ := e
    exact ⟨R,le_rfl,a,len.trans h,rest⟩
  cases test with
  | jump =>
    by_contra no
    exact bad on ⟨R, (show Possible rows 3 v i R from by
      obtain ⟨a,len,rest⟩ := e
      exact ⟨a,by omega,rest⟩),no⟩
  | four =>
    apply easy 2
    by_contra! small
    obtain ⟨z,mem,ret⟩ := back
    have : l = 4 := by omega
    subst l
    exact bad mem ⟨R,ret⟩
  | short => exact easy 3 (by omega)
  | six => exact easy 3 (by omega)

theorem departure (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before rows) 9) {test : Test} (bad : Missing rows kept test)
    (cut : Reserved rows kept (window test))
    {i z R : Fin p} {v y : V} {b : List (Fin p)} {j : ℕ}
    (on : v ∈ kept i) (e : Possible rows j v i R) (lo : 0 < j)
    (hi : j + b.length ≤ 6) (first : Before kept z v y)
    (tail : Guarded kept (fun a x => x = v → a < R) y v b) (nd : (z :: b).Nodup)
    {L : Fin p} (reach : Reach rows (window test) v z L) : L ≤ R := by
  obtain ⟨S,ls,poss⟩ := reach
  refine ls.trans ?_
  by_cases fits : window test + b.length + 2 ≤ 9
  · exact upper ss sub free cut first tail nd fits poss
  have lift {a x u} (h : Before kept a x u) :=
    listBefore_of_sublist (ss a) (sub a) h
  cases test <;> simp only [window] at fits
  · omega
  · omega
  · obtain ⟨a,len,rest⟩ := e
    exact (bad on ⟨R,a,by omega,rest⟩).elim
  · by_contra! lt
    exact bad first.1 ⟨R,⟨y,b,lift first,tail.mono (fun {_ _ _} h => lift h)
      (fun _ _ h => h),nd,by omega⟩,S,lt,poss⟩

end OnlineReachabilityPreservers.TerminalNine
