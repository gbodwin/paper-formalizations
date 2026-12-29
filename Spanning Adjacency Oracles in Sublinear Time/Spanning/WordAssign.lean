import Spanning.WordPass

namespace Spanning.Stage.Word
open Scan Multi Color Memory.CPU Finset
variable {n : ℕ} {A : Type}

def build (old : Vertex n → A) (f : Vertex n → Memory.CPU.Task A) :
    List (Vertex n) → Memory.CPU.Task (Vertex n → A)
  | [] => pure old
  | v::vs => do
    let tail ← build old f vs
    let x ← f v
    iterate
    store tail v x

theorem row_spec (old : Vertex n → A) (f : Vertex n → Memory.CPU.Task A)
    (xs : List (Vertex n)) :
    (∀ v ∈ xs, (build old f xs).val v = (f v).val) ∧
    (build old f xs).steps = (xs.map fun i => (f i).steps).sum+4*xs.length := by
  induction xs with
  | nil => simp [build]
  | cons i xs ih =>
    simp only [build,seq_val,seq_steps,iterate,store,ih.2,List.map_cons,List.sum_cons,
      List.length_cons]
    refine ⟨?_,by omega⟩
    intro v h
    by_cases e : v = i
    · simp [e]
    rw [Function.update_of_ne e]
    exact ih.1 v ((List.mem_cons.mp h).resolve_left e)

theorem all_rows (old : Vertex n → A) (f : Vertex n → Memory.CPU.Task A) :
    (build old f (List.finRange n)).val = (fun v => (f v).val) ∧
    (build old f (List.finRange n)).steps = (∑ i, (f i).steps)+4*n := by
  have h := row_spec old f (List.finRange n)
  refine ⟨funext fun v => h.1 v (List.mem_finRange _),?_⟩
  rw [h.2,List.length_finRange,← list_sum]
  exact congrArg (·+4*n) ((List.perm_ext_iff_of_nodup (List.nodup_finRange n)
    (nodup_toList univ)).mpr (by simp) |>.map (fun i => (f i).steps) |>.sum_eq)

/-- Stop scanning the sampled neighbors at the first center. -/
def seek (cut : ℕ) (w : Vertex n → ℕ) :
    List (Vertex n) → Memory.CPU.Task (Option (Vertex n))
  | [] => ⟨none,1⟩
  | v::vs => do
    let a ← Memory.CPU.load w v
    let skip ← lt a cut
    iterate
    jump
    if skip then seek cut w vs else pure (some v)

theorem seek_spec (cut : ℕ) (w : Vertex n → ℕ) (xs : List (Vertex n)) :
    (seek cut w xs).val = (untilCenter (range cut) w xs).1 ∧
    (seek cut w xs).steps ≤ 1+9*(untilCenter (range cut) w xs).2 := by
  induction xs with
  | nil => simp [seek,untilCenter]
  | cons i xs ih =>
    by_cases h : w i < cut <;>
      simp [seek,untilCenter,lt,Memory.CPU.load,iterate,jump,h,ih.1]
    omega

def row (I : Input n) (l cut : ℕ) (a : OrderTape n) (w : Vertex n → ℕ)
    (v : Vertex n) : Memory.CPU.Task (Option (Vertex n)) := do
  let t ← Price.walk I v id 0 l (a v)
  let c ← seek cut w t.out
  let u ← Memory.CPU.load w v
  let skip ← lt u cut
  jump
  pure (if skip then c else some v)

theorem row_match (I : Input n) (l j : ℕ) (a : OrderTape n) (w : Vertex n → ℕ)
    (v : Vertex n) :
    (row I l (l-2*j) a w v).val = (lowRow I l j a w v).val ∧
    (row I l (l-2*j) a w v).steps ≤ (lowRow I l j a w v).steps := by
  have e := seek_spec (l-2*j) w (Price.walk I v id 0 l (a v)).val.out
  simp only [row,lowRow,seq_val,ret_val,seq_steps,ret_steps,Memory.CPU.load,lt,jump,excluded,
    e.1,decide_eq_true_eq,mem_range,ite_not]
  exact ⟨trivial,by omega⟩

def finalize (cut : ℕ) (w : Vertex n → ℕ) (a : Names n) (v : Vertex n) :
    Memory.CPU.Task (Option (Vertex n)) := do
  let x ← Memory.CPU.load w v
  let y ← Memory.CPU.load a v
  let skip ← lt x cut
  jump
  pure (if skip then y else some v)

noncomputable def assignRows (I : Input n) (l j : ℕ) (a : OrderTape n)
    (w : Vertex n → ℕ) : Memory.CPU.Task (Names n) := do
  let k ← times 2 j
  let cut ← Memory.CPU.sub l k
  let sq ← times l l
  let bound ← times n sq
  let high ← lt bound (volume I.graph)
  jump
  if high then build (fun _ => none) (row I l cut a w) (List.finRange n)
  else
    let t ← Price.centers I cut w univ.toList
    build (fun _ => none) (finalize cut w t) (List.finRange n)

/-- The cached volume is supplied by the header. Charge the six
parameter and branch operations separately. -/
theorem assignment (I : Input n) (l j : ℕ) (a : OrderTape n)
    (w : Vertex n → ℕ) :
    (assignRows I l j a w).val = (allocate I l j a w).val ∧
    (assignRows I l j a w).steps ≤ (allocate I l j a w).steps+6 := by
  simp only [assignRows,seq_val,seq_steps,times,Memory.CPU.sub,lt,jump,decide_eq_true_eq,allocate,pow_two]
  by_cases h : volume I.graph ≤ n*(l*l)
  · simp only [h,not_lt_of_ge h,ite_false,ite_true,seq_steps,seq_val,(all_rows ..).1,
      (all_rows ..).2,finalize,ret_val,ret_steps,Memory.CPU.load,lt,jump,excluded,
      decide_eq_true_eq,sum_const,card_univ,Vertex,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    exact ⟨by funext v; simp only [Scan.install,mem_range,ite_not],by omega⟩
  · have u := sum_le_sum (s := univ) (fun v _ => (row_match I l j a w v).2)
    simp only [h,lt_of_not_ge h,ite_false,ite_true,(all_rows ..).1,(all_rows ..).2,low]
    exact ⟨funext fun v => (row_match I l j a w v).1,by omega⟩

end Spanning.Stage.Word
