import TrialRuntime
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
inductive Peel (α : Type) where
  | read (s t : List α)
  | put (s t y : List α)
  | done (s y : List α)
variable {α : Type}
def peel (last : α → Bool) : Box (List α) (List α × List α) where
  S := Peel α
  start s := .read s []
  step
    | .read (x::s) t => some (if last x then .put s t [x] else .read s (x::t))
    | .put s (x::t) y => some (.put s t (x::y))
    | .put s [] y => some (.done s y)
    | _ => none
  out
    | .done s y => some (s,y)
    | _ => none
theorem front (f : α → Bool) (l : List α) (h : ∀ x ∈ l, f x = false)
    (x : α) (hx : f x = true) (s t : List α) :
    Within (peel f).step (l.length+1) (Peel.read (l++x::s) t) (.put s (l.reverse++t) [x]) := by
  induction l generalizing t with
  | nil => exact .one (by simp [peel,hx])
  | cons y l ih =>
    simp only [List.cons_append,List.length_cons,List.reverse_cons,List.append_assoc]
    exact .cons (by simp [peel,h y (by simp)]) (ih (fun _ g => h _ (by simp [g])) _)
theorem back (f : α → Bool) (s t y : List α) :
    Within (peel f).step (t.length+1) (Peel.put s t y) (.done s (t.reverse++y)) := by
  induction t generalizing y with
  | nil => exact .one rfl
  | cons x t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
def peelCost (k : ℕ) := k+1+(k+1)
theorem peelT (f : α → Bool) (l : List α) (h : ∀ x ∈ l, f x = false)
    (x : α) (hx : f x = true) (s : List α) :
    (peel f).Runs (peelCost l.length) ((l++[x])++s) (s,l++[x]) := by
  have t := front f l h x hx s []
  have u := back f s l.reverse [x]
  rw [List.append_nil] at t
  rw [List.length_reverse,List.reverse_reverse] at u
  rw [List.append_assoc,List.singleton_append]
  exact ⟨_,t.trans u,rfl,rfl⟩
def sign : Symbol → Bool := Sum.elim (fun _ => true) (fun _ => false)
theorem takeQ (w : ℕ) (v : ℚ) (s : Store) :
    (peel sign).Runs (peelCost w) (record w v++s) (s,record w v) := by
  have h (w x y : ℕ) : ∀ u ∈ digits w x y, sign u = false := by
    induction w generalizing x y with
    | zero => simp [digits]
    | succ w ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl|g
      · rfl
      · exact ih _ _ _ g
  simpa only [digits_length,record] using peelT sign _ (h w v.num.natAbs v.den)
    (.inl (decide (v.num < 0))) rfl s
def side (f : Fin n → Bool) := Occ.Stack.row ((List.finRange n).map f)
theorem takeG (f : Fin n → Bool) (s : Grid) :
    (peel Option.isNone).Runs (peelCost n) (side f++s) (s,side f) := by
  simpa only [side,Occ.Stack.row,List.length_map,List.length_finRange] using
    peelT (α:=Option Bool) Option.isNone (((List.finRange n).map f).map some)
      (by simp) none rfl s
theorem fields (M : Cut (Fin n)) : reply M = side M.1 ++ side M.2 := by
  simp [reply,side,Occ.Stack.Tr.packed,Occ.Stack.weakFields,Occ.Stack.tape]
theorem sideLen (f : Fin n → Bool) : (side f).length = n+1 := by simp [side,Occ.Stack.row]
end GraphRegularity.Gate.Trial.Symmetric
