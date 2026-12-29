import PathDiscrepancy.Preprocess

/-! Unit-cost graph preprocessing. Charge the full candidate and incumbent
cost passes at each comparison even if one of them is absent. Count
adjacency probes, extensions and scans for repeated vertices separately. -/
namespace PathDiscrepancy.Search
open Ordered
variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R]
variable {a : V → V → Prop} [DecidableRel a] {w : V → V → R} {s t : V} {p L : List V}
variable {T : List (List V)} {n h : ℕ}

def tests (w : V → V → R) : List (List V) → ℕ
  | [] => 0
  | q::qs => 1 + q.length + (pick w qs).length + tests w qs

def roundWork (a : V → V → Prop) [DecidableRel a] (w : V → V → R)
    (t : V) (T : List (List V)) (s : V) :=
  1 + 2*T.length + tests w (choices a s t T)

omit [DecidableEq V] in
theorem selected_size (w : V → V → R) (len : ∀ p ∈ T, p.length ≤ n) :
    (pick w T).length ≤ n := by
  by_cases ne : pick w T = []
  · simp [ne]
  exact len _ (picked ne)

omit [DecidableEq V] in
theorem tests_le (w : V → V → R) (len : ∀ p ∈ T, p.length ≤ n) :
    tests w T ≤ T.length * (1+2*n) := by
  induction T with
  | nil => simp [tests]
  | cons p ps ih =>
    have tail : ∀ p ∈ ps, p.length ≤ n := fun _ m => len _ (List.mem_cons_of_mem _ m)
    have q := selected_size w tail
    have r := len p (by simp)
    have b := ih tail
    rw [tests,List.length_cons,Nat.succ_mul]
    omega

def quota (n : ℕ) := 1 + 2*n + (n+1)*(1+2*(n+1))

theorem round_le (le : h ≤ L.length) (s : V) :
    roundWork a w t (layer a w L t h) s ≤ quota L.length := by
  have b := layer_length (a := a) (t := t) w L h
  have lim : ∀ p ∈ choices a s t (layer a w L t h), p.length ≤ L.length+1 := by
    intro p hp
    by_cases ne : p = []
    · simp [ne]
    exact (choices_valid (layer_valid a w L t h) hp ne).1.trans (Nat.succ_le_succ le)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _)
    ((tests_le w lim).trans (Nat.mul_le_mul_right _ (by simp [choices]; exact b)))

def buildWork (a : V → V → Prop) [DecidableRel a] (w : V → V → R)
    (L : List V) (t : V) : ℕ → ℕ
  | 0 => 0
  | h+1 => buildWork a w L t h + (L.map (roundWork a w t (layer a w L t h))).sum

theorem map_charge {X : Type*} (K : List X) (f : X → ℕ) (limit : ℕ) (cap : ∀ x, f x ≤ limit) :
    (K.map f).sum ≤ K.length*limit := by
  induction K with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (cap x)

theorem build_le (le : h ≤ L.length) :
    buildWork a w L t h ≤ h * (L.length * quota L.length) := by
  induction h with
  | zero => simp [buildWork]
  | succ h ih =>
    have b := Nat.le_of_succ_le le
    rw [buildWork,Nat.succ_mul]
    exact Nat.add_le_add (ih b) (map_charge _ _ _ (round_le b))

def cleanWork : List V → ℕ
  | [] => 0
  | _::xs => cleanWork xs + 1 + 2*(clean xs).length

theorem cut_size (x : V) (p : List V) : (cut x p).length ≤ p.length := by
  induction p with
  | nil => simp [cut]
  | cons u us ih =>
    rw [cut]
    split
    · exact le_rfl
    exact Nat.le_succ_of_le ih

theorem clean_size (p : List V) : (clean p).length ≤ p.length ∧ cleanWork p ≤ p.length^2 := by
  induction p with
  | nil => simp [clean,cleanWork]
  | cons x xs ih =>
    have b := cut_size x (clean xs)
    rw [clean,cleanWork,List.length_cons]
    constructor
    · split
      · exact Nat.le_succ_of_le (b.trans ih.1)
      exact Nat.succ_le_succ ih.1
    nlinarith [ih.1,ih.2]

end PathDiscrepancy.Search
