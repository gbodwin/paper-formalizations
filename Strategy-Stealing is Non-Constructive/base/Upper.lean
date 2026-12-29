import MakerSpace
namespace Steal.Compute
open DFS Steal.Order
variable {I J : Type} [DecidableEq I] [DecidableEq J]

def ownStart (xs : List I) (i : I) : Position I := ⟨[i],[],xs.erase i,false⟩
def oppStart (xs : List I) (i : I) : Position I := ⟨[],[i],xs.erase i,true⟩
def candidate (C D : Circuit I J) (xs : List I) (i : I) :=
  (solve (mm C D) xs.length (ownStart xs i)).1
def survives (C D : Circuit I J) (xs : List I) (i : I) :=
  !(solve (mm D C) xs.length (oppStart xs i)).1
def pick (xs : List I) (w r : I → Bool) :=
  match xs.find? w with
  | some i => some i
  | none => match xs.find? r with
    | some i => some i
    | none => xs.head?
def answer (C D : Circuit I J) (xs : List I) :=
  pick xs (candidate C D xs) (survives C D xs)
def first (C D : Circuit I J) (i : I) := Force C.wins D.wins false (put nil i) nil
def safe (C D : Circuit I J) (i : I) := ¬ Force D.wins C.wins true nil (put nil i)
def optimalMove (C D : Circuit I J) (i : I) :=
  (∀ j, first C D j → first C D i) ∧ (∀ j, safe C D j → safe C D i)

theorem start_ok (xs : List I) (h : Covers xs) (nd : xs.Nodup) (i : I) :
    correct (ownStart xs i) ∧ correct (oppStart xs i) := by
  constructor <;> refine ⟨nd.erase i,?_⟩ <;> intro j <;>
    simp [ownStart,oppStart,Free,present,nd.mem_erase_iff,h j]

theorem candidate_ok (C D : Circuit I J) (xs : List I) (h : Covers xs) (nd : xs.Nodup) (i : I) :
    (candidate C D xs i = true ↔ first C D i) ∧
    (survives C D xs i = true ↔ safe C D i) := by
  obtain ⟨a,b⟩ := start_ok xs h nd i
  have l := Nat.le_of_lt (shorter xs (h i))
  have z : present ([] : List I) = nil := by funext j; simp [present,nil]
  have e := mm_correct C D xs.length _ a l
  have f := mm_correct D C xs.length _ b l
  unfold forced at e f
  simp only [ownStart,oppStart,added,z] at e f
  refine ⟨e,?_⟩
  unfold survives safe
  rw [← f]
  simp [oppStart]

theorem answer_ok (C D : Circuit I J) (xs : List I) (h : Covers xs) (nd : xs.Nodup)
    (ne : xs ≠ []) : ∃ i, answer C D xs = some i ∧ optimalMove C D i := by
  have ok := candidate_ok C D xs h nd
  unfold answer pick
  cases w : xs.find? (candidate C D xs) with
  | some i =>
    have g := (ok i).1.mp (List.find?_some w)
    exact ⟨i,rfl,fun _ _ => g,fun _ _ => incompatible g⟩
  | none =>
    have no (j : I) (p : first C D j) : False :=
      List.find?_eq_none.mp w j (h j) ((ok j).1.mpr p)
    cases r : xs.find? (survives C D xs) with
    | some i =>
      exact ⟨i,rfl,fun j p => (no j p).elim,fun _ _ => (ok i).2.mp (List.find?_some r)⟩
    | none =>
      have bad (j : I) (p : safe C D j) : False :=
        List.find?_eq_none.mp r j (h j) ((ok j).2.mpr p)
      cases xs with
      | nil => contradiction
      | cons i xs => exact ⟨i,rfl,fun j p => (no j p).elim,fun j p => (bad j p).elim⟩

def mainSlots (n : Nat) := (n+1)*(2*n+7)
def auxSlots (n : Nat) := (n+1)*(n+7)
def slots (n m : Nat) := mainSlots n + auxSlots n + 4*m + 3*n + 20
def runWithin (C D : Circuit I J) (n : Nat) (s : Position I) :=
  Path (mm C D) (mainSlots n) (.visit s,[]) (.ret (solve (mm C D) n s),[])

theorem bothRuns (C D : Circuit I J) (xs : List I) (h : Covers xs) (i : I) :
    runWithin C D xs.length (ownStart xs i) ∧
    runWithin D C xs.length (oppStart xs i) := by
  have m := shorter xs (h i)
  constructor <;> apply root <;> apply bounded <;>
    simp only [load,ownStart,oppStart,List.length_cons,List.length_nil] <;> omega

theorem sizeBound (n m : Nat) : slots n m ≤ 4*(n+m+10)*(n+m+10) := by
  unfold slots mainSlots auxSlots
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_left_comm n 2,
    Nat.mul_assoc]
  omega

/-- The searches are sequential. No table of board positions is stored. -/
theorem maker_space (C D : Circuit I J) (xs : List I) (h : Covers xs) (nd : xs.Nodup)
    (ne : xs ≠ []) :
    (∃ i, answer C D xs = some i ∧ optimalMove C D i) ∧
    (∀ i, runWithin C D xs.length (ownStart xs i) ∧
      runWithin D C xs.length (oppStart xs i)) ∧
    (∀ A : List I, A.length ≤ xs.length → ∀ E, E = C ∨ E = D →
      Path (subsetRules E) (auxSlots A.length) (.visit ([],A),[])
        (.ret (solve (subsetRules E) A.length ([],A)),[])) ∧
    slots xs.length (C.size+D.size) ≤
      4*(xs.length+(C.size+D.size)+10)*(xs.length+(C.size+D.size)+10) :=
  ⟨answer_ok C D xs h nd ne,bothRuns C D xs h,fun A _ E _ => subsetPath E A,sizeBound _ _⟩

end Steal.Compute
