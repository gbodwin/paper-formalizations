import PartialEFT.Checks

/-! A metered list implementation. Every visited recursive clause carries
a charge of one, in addition to every executed callee's charges. -/
namespace PartialEFT.Meter
open Finset
variable {X Y : Type}

abbrev M (X : Type) := X × ℕ

def first (f : X → M (Option Y)) : List X → M (Option Y)
  | [] => (none,1)
  | x::xs =>
    let u := f x
    match u.1 with
    | some y => (some y,u.2+1)
    | none =>
      let v := first f xs
      (v.1,u.2+v.2+1)

def collect (f : X → M (Option Y)) : List X → M (List Y)
  | [] => ([],1)
  | x::xs =>
    let u := f x
    let v := collect f xs
    (match u.1 with
     | some y => y::v.1
     | none => v.1, u.2+v.2+1)

theorem first_value (f : X → M (Option Y)) (l : List X) :
    (first f l).1 = (l.filterMap fun x => (f x).1).head? := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [first,List.filterMap_cons]
    cases (f x).1 <;> simp [ih]

theorem collect_value (f : X → M (Option Y)) (l : List X) :
    (collect f l).1 = l.filterMap (fun x => (f x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,List.filterMap_cons]
    cases (f x).1 <;> simp [ih]

def scanCost (len work : ℕ) := len*(work+1)+1

theorem first_cost (f : X → M (Option Y)) (l : List X) (b : ℕ)
    (bound : ∀ x, (f x).2 ≤ b) : (first f l).2 ≤ scanCost l.length b := by
  induction l with
  | nil => simp [first,scanCost]
  | cons x xs ih =>
    have := bound x
    unfold scanCost at *
    rw [first,List.length_cons,Nat.succ_mul]
    cases (f x).1 <;> simp only <;> omega

theorem collect_cost (f : X → M (Option Y)) (l : List X) (b : ℕ)
    (bound : ∀ x, (f x).2 ≤ b) : (collect f l).2 ≤ scanCost l.length b := by
  induction l with
  | nil => simp [collect,scanCost]
  | cons x xs ih =>
    have := bound x
    unfold scanCost at *
    rw [collect,List.length_cons,Nat.succ_mul]
    simp only
    omega

def reverse (xs acc : List X) : M (List X) :=
  match xs with
  | [] => (acc,1)
  | x::ys =>
    let z := reverse ys (x::acc)
    (z.1,z.2+1)

theorem reverse_spec (xs acc : List X) :
    reverse xs acc = (xs.reverse ++ acc,xs.length+1) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [reverse,ih]

def size : List X → M ℕ
  | [] => (0,1)
  | _::xs => let z := size xs; (z.1+1,z.2+1)

theorem size_spec (xs : List X) : size xs = (xs.length,xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [size,ih]

variable [LinearOrder X]

def contains (x : X) : List X → M Bool
  | [] => (false,1)
  | y::ys =>
    if x = y then (true,1)
    else let z := contains x ys; (z.1,z.2+1)

theorem contains_spec (x : X) (xs : List X) :
    ((contains x xs).1 = true ↔ x ∈ xs) ∧ (contains x xs).2 ≤ xs.length+1 := by
  induction xs with
  | nil => simp [contains]
  | cons y ys ih =>
    rw [contains]; split
    · rename_i eq; simp [eq]
    · rename_i ne; simp [ne,ih.1,ih.2]

def remove (xs p : List X) :=
  collect (fun x => let z := contains x p; (if z.1 then none else some x,z.2+1)) xs

def ins (x : X) : List X → M (List X)
  | [] => ([x],1)
  | y::ys =>
    if x < y then (x::y::ys,1)
    else if x = y then (y::ys,1)
    else let z := ins x ys; (y::z.1,z.2+1)

theorem ins_cost (x : X) (xs : List X) : (ins x xs).2 ≤ xs.length+1 := by
  induction xs with
  | nil => simp [ins]
  | cons y ys ih =>
    rw [ins]
    split
    · simp
    · split <;> simp [ih]

theorem ins_mem (x y : X) (xs : List X) :
    y ∈ (ins x xs).1 ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [ins]
  | cons z zs ih =>
    rw [ins]
    split
    · simp
    · split <;> simp_all [or_left_comm]

theorem ins_order (x : X) (xs : List X) (h : xs.Pairwise (· < ·)) :
    (ins x xs).1.Pairwise (· < ·) := by
  induction xs with
  | nil => simp [ins]
  | cons y ys ih =>
    rw [ins]
    obtain ⟨hy,hs⟩ := List.pairwise_cons.mp h
    split
    · rename_i lt
      exact List.pairwise_cons.mpr ⟨by
        intro z m
        rcases List.mem_cons.mp m with rfl|m
        · exact lt
        · exact lt_trans lt (hy z m), List.pairwise_cons.mpr ⟨hy,hs⟩⟩
    · split
      · exact List.pairwise_cons.mpr ⟨hy,hs⟩
      · rename_i n ne
        refine List.pairwise_cons.mpr ⟨?_,ih hs⟩
        intro z m
        rcases (ins_mem _ _ _).mp m with rfl|m
        · exact lt_of_le_of_ne (le_of_not_gt n) (Ne.symm ne)
        · exact hy _ m

theorem ordered {s : Finset X} {xs : List X} (h : xs.Pairwise (· < ·))
    (m : ∀ x, x ∈ xs ↔ x ∈ s) : xs = s.sort (· ≤ ·) := by
  have n : xs.Nodup := h.imp (fun p => ne_of_lt p)
  have eq : xs.toFinset = s := by ext x; simp [m]
  rw [← eq]
  exact ((List.toFinset_sort _ n).mpr (h.imp (fun p => le_of_lt p))).symm

theorem ins_value (x : X) (s : Finset X) :
    (ins x (s.sort (· ≤ ·))).1 = (insert x s).sort (· ≤ ·) :=
  ordered (ins_order _ _ s.sortedLT_sort.pairwise) (by intro y; simp [ins_mem])

def sort : List X → M (List X)
  | [] => ([],1)
  | x::xs =>
    let u := sort xs
    let v := ins x u.1
    (v.1,u.2+v.2+1)

theorem sort_value (xs : List X) : (sort xs).1 = xs.toFinset.sort (· ≤ ·) := by
  induction xs with
  | nil => simp [sort]
  | cons x xs ih => simp only [sort,ih,ins_value,List.toFinset_cons]

theorem sort_cost (xs : List X) : (sort xs).2 ≤ (xs.length+1)^2 := by
  induction xs with
  | nil => simp [sort]
  | cons x xs ih =>
    simp only [sort,List.length_cons,sort_value]
    have h := ins_cost x (xs.toFinset.sort (· ≤ ·))
    rw [length_sort] at h
    nlinarith [List.toFinset_card_le xs]

theorem remove_value (s : Finset X) (p : List X) :
    (remove (s.sort (· ≤ ·)) p).1 = (s \ p.toFinset).sort (· ≤ ·) := by
  have eq : ∀ l : List X, (remove l p).1 = l.filter (fun x => !(contains x p).1) := by
    intro l
    unfold remove
    rw [collect_value]
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filterMap_cons,List.filter_cons]
      cases eq : (contains x p).1 <;> simp [ih,eq]
  rw [eq]
  apply ordered (s.sortedLT_sort.pairwise.filter _)
  intro x
  simp [← (contains_spec x p).1]

theorem remove_cost (xs p : List X) :
    (remove xs p).2 ≤ scanCost xs.length (p.length+2) :=
  collect_cost _ _ _ (fun x => Nat.add_le_add_right (contains_spec x p).2 _)

end PartialEFT.Meter
