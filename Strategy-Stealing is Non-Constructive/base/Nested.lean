import Upper
import BitHard
namespace Steal.DFS
variable {S X : Type} {g : Rules S X} {a b : Config S X} {cap : Nat}

/-- Attach a local storage check to each configuration of a concrete trace. -/
inductive Checked (g : Rules S X) (P : Config S X → Prop) : Config S X → Config S X → Prop
| last {x : Config S X} : P x → Checked g P x x
| advance {x y : Config S X} : P x → Checked g P (step g x) y → Checked g P x y

theorem inspect (trace : Path g cap a b) (Q P : Config S X → Prop) (start : Q a)
    (next : ∀ c, Q c → Q (step g c)) (bound : ∀ c, Q c → space g c ≤ cap → P c) :
    Checked g P a b := by
  induction trace with
  | refl m => exact .last (bound _ start m)
  | next m _ ih => exact .advance (bound _ start m) (ih (next _ start))
end Steal.DFS

namespace Steal.Compute
open DFS
variable {I J : Type} [DecidableEq I] [DecidableEq J]

def incl (L : List I) (s : Position I) := ∀ i ∈ L, i ∈ s.free
def live (n : Nat) (cfg : Config (Position I) I) :=
  (∀ f ∈ cfg.2, load f.1 ≤ n ∧ f.2.1 ∈ f.1.free ∧ incl f.2.2 f.1) ∧
  match cfg.1 with
  | .visit s => load s ≤ n
  | .seek s xs => load s ≤ n ∧ incl xs s
  | .ret _ => True
theorem liveStep (C D : Circuit I J) (n : Nat) (cfg : Config (Position I) I) :
    live n cfg → live n (step (mm C D) cfg) := by
  rcases cfg with ⟨cmd,k⟩
  intro ok
  obtain ⟨stack,a⟩ := ok
  cases cmd with
  | visit s =>
    rw [step]
    split
    · exact ⟨stack,trivial⟩
    · exact ⟨stack,a,fun _ m => m⟩
  | seek s xs =>
    cases xs with
    | nil => exact ⟨stack,trivial⟩
    | cons x xs =>
      change load s ≤ n ∧ incl (x::xs) s at a
      have m := a.2 x (by simp)
      rw [step]
      constructor
      · intro f h
        rcases List.mem_cons.mp h with rfl|h
        · exact ⟨a.1,m,fun j hj => a.2 j (by simp [hj])⟩
        · exact stack f h
      · change load (play s x) ≤ n
        rw [(reduces s x m).2]
        exact a.1
  | ret v =>
    cases k with
    | nil => exact ⟨stack,trivial⟩
    | cons f k =>
      obtain ⟨s,i,xs⟩ := f
      have z := stack (s,i,xs) (by simp)
      have rem : ∀ f ∈ k, load f.1 ≤ n ∧ f.2.1 ∈ f.1.free ∧ incl f.2.2 f.1 :=
        fun f h => stack f (List.mem_cons_of_mem _ h)
      rw [step]
      split
      · exact ⟨rem,trivial⟩
      · exact ⟨rem,z.1,z.2.2⟩

/-- The gate banks, code and operand stack are used while the mask stack
    and the game stack are both suspended. -/
def Local (E : Circuit I J) (outside cap : Nat) (cfg : Config (Mask I) Bool) :=
  let saved := outside + space (subsetRules E) cfg
  saved + 4*E.size ≤ cap ∧
  ∀ A T k, cfg = (.visit (A,T),k) →
    ∀ L R, E.layers = L ++ R →
      (L.foldl (update A) []).length ≤ E.size ∧
      ∀ e, (e = E.out ∨ ∃ M ∈ E.layers, ∃ j, (j,e) ∈ M) →
        (post e).length ≤ E.size ∧
        ∀ bank : List J, ∀ u v, post e = u ++ v →
          (u.foldl (op A bank) []).length ≤ E.size

def Call (E : Circuit I J) (outside cap : Nat) (A : List I) :=
  Checked (subsetRules E) (Local E outside cap) (.visit ([],A),[])
    (.ret (solve (subsetRules E) A.length ([],A)),[])
def ReadyAt (C D : Circuit I J) (n cap : Nat) (cfg : Config (Position I) I) :=
  let saved := space (mm C D) cfg + 3*n + 20
  saved ≤ cap ∧ ∀ s k, cfg = (.visit s,k) →
    Call C saved cap s.own ∧ Call D saved cap s.opp

theorem auxCheck (E : Circuit I J) (n m outside : Nat)
    (small : E.size ≤ m) (room : outside ≤ mainSlots n + 3*n+20)
    (A : List I) (le : A.length ≤ n) :
    Call E outside (slots n m) A := by
  apply inspect (subsetPath E A) (fun _ => True) _ trivial (fun _ _ => trivial)
  intro cfg _ h
  have a : (A.length+1)*(A.length+7) ≤ auxSlots n :=
    Nat.mul_le_mul (by omega) (by omega)
  constructor
  · unfold slots; omega
  · intro B T k _ L R e
    exact layerSpace E B L R e

theorem nested (C D : Circuit I J) (s : Position I) (n : Nat)
    (ok : load s ≤ n) (p : runWithin C D n s) :
    Checked (mm C D) (ReadyAt C D n (slots n (C.size+D.size)))
      (.visit s,[]) (.ret (solve (mm C D) n s),[]) := by
  apply inspect p (live n) _ ⟨by simp,ok⟩ (liveStep C D n)
  intro cfg good h
  constructor
  · unfold slots; omega
  · intro t k eq
    subst cfg
    have a : load t ≤ n := good.2
    unfold load at a
    exact ⟨auxCheck C _ _ _ (by omega) (by omega) _ (by omega),
      auxCheck D _ _ _ (by omega) (by omega) _ (by omega)⟩

def Verified (C D : Circuit I J) (n : Nat) (s : Position I) :=
  Checked (mm C D) (ReadyAt C D n (slots n (C.size+D.size)))
      (.visit s,[]) (.ret (solve (mm C D) n s),[])
theorem certified (C D : Circuit I J) (xs : List I) (h : Covers xs) (i : I) :
    Verified C D xs.length (ownStart xs i) ∧ Verified D C xs.length (oppStart xs i) := by
  have m := shorter xs (h i)
  have q := bothRuns C D xs h i
  exact ⟨nested _ _ _ _ (by simp [load,ownStart]; omega) q.1,
    nested _ _ _ _ (by simp [load,oppStart]; omega) q.2⟩
end Steal.Compute
