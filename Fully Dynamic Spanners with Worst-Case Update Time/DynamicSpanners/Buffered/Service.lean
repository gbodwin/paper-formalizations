import DynamicSpanners.Buffered.Patch
import DynamicSpanners.Buffered.Copies

namespace DynamicSpanners.Buffered
open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

def Updates (E : ℕ → V × V) (g : ℕ → Graph V) :=
  g 0 = ∅ ∧ ∀ i, g (i+1) = insert (E i) (g i) ∨ g i = insert (E i) (g (i+1))

/-- The tasks for a single edit. The graph argument is the smaller of the two graphs.
Each arc examined gets one task. Each record deletion and addition gets one task
including its bucket minimum refresh. One task handles the two endpoints and input edit. -/
inductive Task (V : Type*)
  | endpoints
  | inspect (e : V × V)
  | remove (r : (V × V) × V × V)
  | add (r : (V × V) × V × V)

noncomputable def batch (W : ℕ) (H L : Finset V) (g : Graph V) (e : V × V)
    (forward : Bool) : List (Task V) :=
  let r := review W H L g e
  let old := if forward then g else insert e g
  let new := if forward then insert e g else g
  [.endpoints] ++ r.toList.map Task.inspect ++
    (index W H L old r).toList.map Task.remove ++ (index W H L new r).toList.map Task.add

theorem batch_bound (W k : ℕ) (xs : List V) (L : Finset V) (g : Graph V) (e : V × V)
    (forward : Bool) :
    (batch W (sample k xs) L g e forward).length ≤ 16*(W+1+spike k e xs) := by
  let H := sample k xs
  let r := review W H L g e
  have one := index_bound W H L (if forward then g else insert e g) r
  have two := index_bound W H L (if forward then insert e g else g) r
  have three := review_size W k xs L g e
  simp only [batch,List.length_append,List.length_map,length_toList,List.length_cons,List.length_nil]
  unfold r H at one two
  omega

variable (E : ℕ → V × V) (g : ℕ → Graph V) (W d x B : ℕ) (xs : List V)

noncomputable def jobs (i : ℕ) :=
  let f := decide (g (i+1) = insert (E i) (g i))
  batch W (seed x xs W) (seed x xs d) (if f then g i else g (i+1)) (E i) f

def capacity (W B : ℕ) := 16*(W+1+B)

noncomputable def backlog : ℕ → List (Task V)
  | 0 => []
  | i+1 => (backlog i ++ jobs E g W d x xs i).drop (capacity W B)

noncomputable def served (i : ℕ) :=
  (backlog E g W d x B xs i ++ jobs E g W d x xs i).take (capacity W B)

theorem server_bound (i : ℕ) :
    (served E g W d x B xs i).length ≤ capacity W B := by
  rw [served,List.length_take]; exact min_le_left ..

theorem lag_bound (i : ℕ) :
    (backlog E g W d x B xs i).length ≤ 16*debt E (draws (Fintype.card V) x W) B xs i := by
  induction i with
  | zero => simp [backlog]
  | succ i ih =>
    let f := decide (g (i+1) = insert (E i) (g i))
    have h : (jobs E g W d x xs i).length ≤
        16*(W+1+spike (draws (Fintype.card V) x W) (E i) xs) :=
      batch_bound _ _ _ _ (if f then g i else g (i+1)) _ f
    rw [backlog,List.length_drop,List.length_append,debt,capacity]
    omega

noncomputable def through (F : ℕ → List (Task V)) : ℕ → List (Task V)
  | 0 => []
  | i+1 => through F i ++ F i

theorem server_order (t : ℕ) :
    through (served E g W d x B xs) t ++ backlog E g W d x B xs t =
      through (jobs E g W d x xs) t := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [through,through,served,backlog,List.append_assoc,List.take_append_drop,
        ← List.append_assoc,ih]

theorem caught_up (t : ℕ) (h : Ready E W x B t xs) :
    through (served E g W d x B xs) t = through (jobs E g W d x xs) t := by
  have z := lag_bound E g W d x B xs t
  unfold Ready at h
  rw [h,Nat.mul_zero] at z
  simpa [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z)] using
    server_order E g W d x B xs t

end DynamicSpanners.Buffered
