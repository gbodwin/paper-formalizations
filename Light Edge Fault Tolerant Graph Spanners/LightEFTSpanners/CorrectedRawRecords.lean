import Mathlib.Data.Sym.Sym2
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

/-! Raw positive rational simple graphs. The seed is represented by a list
of unordered endpoint keys. The candidate producer never enumerates a
mathematical finset or calls a real comparator. -/
namespace LightEFTSpanners.Raw

abbrev Key (n : ℕ) := Sym2 (Fin n)

structure Row (n : ℕ) where
  id : ℕ
  u : Fin n
  v : Fin n
  weight : ℚ
  deriving Repr, DecidableEq

variable {n : ℕ}

def Row.key (r : Row n) : Key n := s(r.u,r.v)

def Valid (xs : List (Row n)) : Prop :=
  (xs.map Row.id).Nodup ∧ (xs.map Row.key).Nodup ∧
  ∀ r ∈ xs, r.u ≠ r.v ∧ 0 < r.weight

instance (xs : List (Row n)) : Decidable (Valid xs) := by
  unfold Valid
  infer_instance

def validate (xs : List (Row n)) : Bool := decide (Valid xs)

@[simp] theorem validate_iff (xs : List (Row n)) : validate xs = true ↔ Valid xs :=
  decide_eq_true_iff

def weight : List (Row n) → Key n → ℚ :=
  List.rec (fun _ => 0) (fun r _ more e => if r.key = e then r.weight else more e)

theorem weight_cons (r : Row n) (rs : List (Row n)) (e : Key n) :
    weight (r :: rs) e = if r.key = e then r.weight else weight rs e := rfl

theorem weight_at {xs : List (Row n)} (hd : (xs.map Row.key).Nodup)
    {r : Row n} (hr : r ∈ xs) : weight xs r.key = r.weight := by
  induction xs with
  | nil => simp at hr
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    rcases List.mem_cons.mp hr with rfl | h
    · simp [weight_cons]
    · have hne : x.key ≠ r.key := fun he => hd.1 (he.symm ▸ List.mem_map_of_mem h)
      simp [weight_cons,hne,ih hd.2 h]

theorem weight_absent {xs : List (Row n)} {e : Key n}
    (he : e ∉ xs.map Row.key) : weight xs e = 0 := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at he
    simpa only [weight_cons,ite_eq_right (Ne.symm he.1)] using ih he.2

theorem weight_nonneg {xs : List (Row n)} (hv : Valid xs) (e : Key n) :
    0 ≤ weight xs e := by
  by_cases he : e ∈ xs.map Row.key
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    rw [weight_at hv.2.1 hr]
    exact (hv.2.2 r hr).2.le
  · rw [weight_absent he]

/-- Full right fold. Charge each key read, equality, branch and list
inspection even if a match has already been found. -/
def member (e : Key n) : List (Key n) → Bool × ℕ :=
  List.rec (false,1) (fun d _ z => (if e = d then true else z.1,z.2+4))

theorem member_cons (e d : Key n) (ds : List (Key n)) :
    member e (d :: ds) = (if e = d then true else (member e ds).1,
      (member e ds).2+4) := rfl

theorem member_spec (e : Key n) (ds : List (Key n)) :
    ((member e ds).1 = true ↔ e ∈ ds) ∧ (member e ds).2 ≤ 4*ds.length+1 := by
  induction ds with
  | nil => simp [member]
  | cons d ds ih =>
    by_cases he : e = d
    · subst d; simp [member_cons]; omega
    · simp only [member_cons,he,ite_false,List.mem_cons,false_or,List.length_cons]
      exact ⟨ih.1,by omega⟩

/-- Inspect each cell, read and compare weights, branch, and allocate
one cell. Even a discarded recursive result is charged. -/
def put (r : Row n) : List (Row n) → List (Row n) × ℕ :=
  List.rec ([r],2) (fun x xs z =>
    (if x.weight ≤ r.weight then r :: x :: xs else x :: z.1,z.2+6))

theorem put_cons (r x : Row n) (xs : List (Row n)) :
    put r (x :: xs) = (if x.weight ≤ r.weight then r :: x :: xs
      else x :: (put r xs).1,(put r xs).2+6) := rfl

abbrev Before (a b : Row n) := b.weight ≤ a.weight

theorem put_spec (r : Row n) (xs : List (Row n)) :
    (put r xs).1 = xs.orderedInsert Before r ∧ (put r xs).2 ≤ 6*xs.length+2 := by
  induction xs with
  | nil => simp [put]
  | cons x xs ih =>
    simp only [put_cons,List.orderedInsert_cons,Before,List.length_cons]
    split
    · exact ⟨rfl,by omega⟩
    · exact ⟨congrArg (List.cons x) ih.1,by omega⟩

/-- The raw pass charges list inspection, reading the row, forming its
key and branching in addition to the two subroutines. -/
def prepare (seed : List (Key n)) : List (Row n) → List (Row n) × ℕ :=
  List.rec ([],1) (fun r _ z =>
    let m := member r.key seed
    if m.1 then (z.1,z.2+m.2+4) else
    let p := put r z.1
    (p.1,z.2+m.2+4+p.2))

theorem prepare_cons (seed : List (Key n)) (r : Row n) (rs : List (Row n)) :
    prepare seed (r :: rs) =
    let z := prepare seed rs
    let m := member r.key seed
    if m.1 then (z.1,z.2+m.2+4) else
    let p := put r z.1
    (p.1,z.2+m.2+4+p.2) := rfl

def outside (seed : List (Key n)) (xs : List (Row n)) :=
  xs.filter fun r => decide (r.key ∉ seed)

theorem prepare_value (seed : List (Key n)) (xs : List (Row n)) :
    (prepare seed xs).1 = (outside seed xs).insertionSort Before := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    by_cases h : r.key ∈ seed
    · have hm := (member_spec r.key seed).1.mpr h
      simp [prepare_cons,hm,outside,h] at ih ⊢
      exact ih
    · have hm := mt (member_spec r.key seed).1.mp h
      simp only [prepare_cons,ite_eq_right hm,(put_spec r _).1,ih]
      simp [outside,h]

theorem prepare_perm (seed : List (Key n)) (xs : List (Row n)) :
    (prepare seed xs).1.Perm (outside seed xs) := by
  rw [prepare_value]
  exact List.perm_insertionSort _ _

theorem prepare_length (seed : List (Key n)) (xs : List (Row n)) :
    (prepare seed xs).1.length ≤ xs.length :=
  (prepare_perm seed xs).length_eq.le.trans (List.length_filter_le _ _)

theorem prepare_sorted (seed : List (Key n)) (xs : List (Row n)) :
    (prepare seed xs).1.Pairwise Before := by
  let _ : Std.Total (@Before n) := ⟨fun x y => le_total y.weight x.weight⟩
  let _ : IsTrans (Row n) Before := ⟨fun _ _ _ h g => le_trans g h⟩
  rw [prepare_value]
  exact List.pairwise_insertionSort _ _

theorem prepare_work (seed : List (Key n)) (xs : List (Row n)) :
    (prepare seed xs).2 ≤ 1+xs.length*(4*seed.length+7+6*xs.length) := by
  induction xs with
  | nil => simp [prepare]
  | cons r xs ih =>
    have hm := (member_spec r.key seed).2
    have hp := (put_spec r (prepare seed xs).1).2
    have hl := prepare_length seed xs
    simp only [prepare_cons,List.length_cons]
    split <;> dsimp only <;> nlinarith

private theorem put_ties (w : ℚ) (r : Row n) (xs : List (Row n)) :
    ((put r xs).1.filter fun x => decide (x.weight = w)) =
    ((r :: xs).filter fun x => decide (x.weight = w)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [put_cons]
    split
    · rfl
    · rename_i h
      by_cases hr : r.weight = w
      · have hx : x.weight ≠ w := fun he => h (le_of_eq (he.trans hr.symm))
        simpa [List.filter_cons,hr,hx] using ih
      · simp only [List.filter_cons,ih,hr,decide_false,Bool.false_eq_true,ite_false]

/-- Equal-weight records retain their original order in the returned list.
The tail-first voting recursion therefore visits ties in reverse input order. -/
theorem prepare_ties (w : ℚ) (seed : List (Key n)) (xs : List (Row n)) :
    ((prepare seed xs).1.filter fun x => decide (x.weight = w)) =
    ((outside seed xs).filter fun x => decide (x.weight = w)) := by
  rw [prepare_value]
  generalize outside seed xs = ys
  induction ys with
  | nil => rfl
  | cons r rs ih =>
    rw [List.insertionSort_cons,← (put_spec r _).1,put_ties]
    simp only [List.filter_cons,ih]

end LightEFTSpanners.Raw

namespace LightEFTSpanners.Raw
variable {n : ℕ}

/-- Emit a list of keys for the voting recursion. Each step reads the
record and forms and writes its key. -/
def emit : List (Row n) → List (Key n) × ℕ :=
  List.rec ([],1) (fun x _ ys => (x.key :: ys.1,ys.2+3))

theorem emit_cons (r : Row n) (rs : List (Row n)) :
    emit (r :: rs) = (r.key :: (emit rs).1,(emit rs).2+3) := rfl

theorem emit_spec (xs : List (Row n)) :
    (emit xs).1 = xs.map Row.key ∧ (emit xs).2 = 1+3*xs.length := by
  induction xs with
  | nil => simp [emit]
  | cons r rs ih =>
    simp only [emit_cons,List.map_cons,ih.1,ih.2,List.length_cons]
    constructor
    · trivial
    · omega

def candidates (xs : List (Row n)) (seed : List (Key n)) : List (Key n) × ℕ :=
  let z := prepare seed xs
  let k := emit z.1
  (k.1,z.2+k.2)

theorem candidates_work (xs : List (Row n)) (seed : List (Key n)) :
    (candidates xs seed).2 ≤ 2+xs.length*(4*seed.length+10+6*xs.length) := by
  simp only [candidates,(emit_spec _).2]
  have hp := prepare_work seed xs
  have hl := prepare_length seed xs
  nlinarith

theorem candidates_value (xs : List (Row n)) (seed : List (Key n)) :
    (candidates xs seed).1 = (prepare seed xs).1.map Row.key :=
  (emit_spec _).1

theorem prepared_mem (xs : List (Row n)) (seed : List (Key n)) (r : Row n) :
    r ∈ (prepare seed xs).1 ↔ r ∈ xs ∧ r.key ∉ seed := by
  rw [(prepare_perm seed xs).mem_iff]
  simp [outside]

theorem candidates_mem (xs : List (Row n)) (seed : List (Key n)) (e : Key n) :
    e ∈ (candidates xs seed).1 ↔ e ∈ xs.map Row.key ∧ e ∉ seed := by
  rw [candidates_value]
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hs⟩ := (prepared_mem xs seed r).mp hr
    exact ⟨List.mem_map_of_mem hm,hs⟩
  · rintro ⟨he,hs⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact List.mem_map_of_mem ((prepared_mem xs seed r).mpr ⟨hr,hs⟩)

theorem prepared_unique {xs : List (Row n)} (hv : Valid xs) (seed : List (Key n)) :
    ((prepare seed xs).1.map Row.id).Nodup ∧ (candidates xs seed).1.Nodup := by
  have sub : List.Sublist (outside seed xs) xs := List.filter_sublist
  rw [candidates_value]
  exact ⟨((prepare_perm seed xs).map Row.id).nodup_iff.mpr
    (hv.1.sublist (sub.map Row.id)), ((prepare_perm seed xs).map Row.key).nodup_iff.mpr
    (hv.2.1.sublist (sub.map Row.key))⟩

theorem candidates_sorted {xs : List (Row n)} (hv : Valid xs) (seed : List (Key n)) :
    (candidates xs seed).1.Pairwise (fun e d => weight xs d ≤ weight xs e) := by
  rw [candidates_value,List.pairwise_map]
  apply (List.Pairwise.and_mem.mp (prepare_sorted seed xs)).imp
  intro a b hab
  rw [weight_at hv.2.1 ((prepared_mem xs seed b).mp hab.2.1).1,
      weight_at hv.2.1 ((prepared_mem xs seed a).mp hab.1).1]
  exact hab.2.2

end LightEFTSpanners.Raw
