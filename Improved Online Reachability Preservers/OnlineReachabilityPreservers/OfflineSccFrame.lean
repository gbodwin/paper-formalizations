import OnlineReachabilityPreservers.OfflineSccProgram

/-! A frame for the disjoint ports of the three native workers. -/
namespace OnlineReachabilityPreservers.OfflineScc
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)

open OfflineController (Port greedy divider)
abbrev Left := Fin 69 → Word
abbrev Mid := Port → Word
abbrev Right := Fin 68 → Word
abbrev Tapes := Slot → Word
def blank {K : Type} : K → Word := fun _ => []

def box (x : Left) (y : Mid) (z : Right) (s o : Word) : Tapes
  | .inl i => x i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl i)) => z i
  | .inr (.inr (.inr false)) => s
  | .inr (.inr (.inr true)) => o

section
variable (x : Left) (y : Mid) (z : Right) (s o : Word)

theorem set_u (i : Fin 69) (val : Word) :
    Function.update (box x y z s o) (u i) val = box (Function.update x i val) y z s o := by
  funext k
  rcases k with j|j|j|(_|_) <;> try rfl
  change Function.update (box x y z s o) (u i) val (u j) = Function.update x i val j
  by_cases eq : j = i
  · subst j; rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne (fun h => eq (u.injective h))]
    rw [Function.update_of_ne eq]
    rfl

theorem set_v (i : Port) (val : Word) :
    Function.update (box x y z s o) (v i) val = box x (Function.update y i val) z s o := by
  funext k
  rcases k with j|j|j|(_|_) <;> try rfl
  change Function.update (box x y z s o) (v i) val (v j) = Function.update y i val j
  by_cases eq : j = i
  · subst j; rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne (fun h => eq (v.injective h))]
    rw [Function.update_of_ne eq]
    rfl

theorem set_w (i : Fin 68) (val : Word) :
    Function.update (box x y z s o) (w i) val = box x y (Function.update z i val) s o := by
  funext k
  rcases k with j|j|j|(_|_) <;> try rfl
  change Function.update (box x y z s o) (w i) val (w j) = Function.update z i val j
  by_cases eq : j = i
  · subst j; rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne (fun h => eq (w.injective h))]
    rw [Function.update_of_ne eq]
    rfl

theorem set_tmp (val : Word) :
    Function.update (box x y z s o) tmp val = box x y z val o := by
  funext k
  rcases k with j|j|j|(_|_) <;> rfl

theorem set_out (val : Word) :
    Function.update (box x y z s o) out val = box x y z s val := by
  funext k
  rcases k with j|j|j|(_|_) <;> rfl

end

variable (A : Prepare) (B : Lift)

abbrev state (l : Label A B) (t : Tapes) : (machine A B).Cfg := ⟨some l,idle A B,t⟩
abbrev Run (l : Label A B) (t : Tapes) (k : Label A B) (z : Tapes) (time : ℕ) :=
  EvalsToInTime (machine A B).step (state A B l t) (some (state A B k z)) time

variable {A B}

def chain {l j k : Label A B} {x y z : Tapes} {s t : ℕ}
    (left : Run A B l x j y s) (right : Run A B j y k z t) :
    Run A B l x k z (s+t) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

def route {i j : Slot} {l k : Label A B} {prefixes : Word} {h : i ≠ j}
    (on : code A B l = (shift A B i j h l k prefixes).code) (t : Tapes) (a b : Word)
    (src : t i = a) (dst : t j = b) :
    Run A B l t k (Function.update (Function.update t j (prefixes ++ a.reverse ++ b)) i []) (a.length+1) := by
  have run := (shift A B i j h l k prefixes).runAll (host := code A B) on a t src rfl
  change Run A B l t k (Function.update (Function.update t j (prefixes ++ a.reverse ++ t j)) i []) _ at run
  rw [dst] at run
  exact run

end OnlineReachabilityPreservers.OfflineScc
