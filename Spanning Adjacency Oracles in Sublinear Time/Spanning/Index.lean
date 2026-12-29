import Spanning.Packed

/-! Maintain all group counts, degree sums, and slot bijections by a
single pass at initialization, then deletion of exactly the active rows. -/
namespace Spanning.Sampling
open Finset
variable {V : Type} [DecidableEq V]

abbrev Index (V : Type) := ℕ → Packed V

def Ok (a : Index V) (S : Finset V) (d : V → ℕ) : Prop :=
  ∀ i, (a i).Valid (groups S d i) d

def belongs (d : V → ℕ) (i : ℕ) (x : V) := d x ≠ 0 ∧ Nat.log 2 (d x) = i

instance (d : V → ℕ) (i : ℕ) (x : V) : Decidable (belongs d i x) := by
  unfold belongs
  infer_instance

omit [DecidableEq V] in
theorem mem_group {x : V} {S : Finset V} {d : V → ℕ} {i : ℕ} :
    x ∈ groups S d i ↔ x ∈ S ∧ belongs d i x := by
  simp [groups,support,belongs,and_assoc]

def addAt (a : Index V) (d : V → ℕ) (x : V) : Index V :=
  fun i => if belongs d i x then (a i).push d x else a i

def delAt (a : Index V) (d : V → ℕ) (x : V) : Index V :=
  fun i => if belongs d i x then (a i).drop d x else a i

variable {a : Index V} {S : Finset V} {d : V → ℕ} {x : V}

theorem Ok.add (ok : Ok a S d) (hx : x ∉ S) :
    Ok (addAt a d x) (insert x S) d := by
  intro i
  unfold addAt
  split
  · rename_i yes
    have h : groups (insert x S) d i = insert x (groups S d i) := by
      ext y
      by_cases eq : y = x <;> simp [eq,mem_group,yes]
    rw [h]
    exact (ok i).push_valid fun g => hx (mem_group.mp g).1
  · rename_i no
    have h : groups (insert x S) d i = groups S d i := by
      ext y
      by_cases eq : y = x <;> simp [eq,mem_group,no]
    rw [h]
    exact ok i

theorem Ok.del (ok : Ok a S d) (hx : x ∈ S) :
    Ok (delAt a d x) (S.erase x) d := by
  intro i
  unfold delAt
  split
  · rename_i yes
    have h : groups (S.erase x) d i = (groups S d i).erase x := by
      ext y
      simp [mem_group,and_assoc]
    rw [h]
    exact (ok i).drop_valid (mem_group.mpr ⟨hx,yes⟩)
  · rename_i no
    have h : groups (S.erase x) d i = groups S d i := by
      ext y
      by_cases eq : y = x <;> simp [eq,mem_group,no]
    rw [h]
    exact ok i

def populate (base : V) (d : V → ℕ) (xs : List V) : Index V :=
  xs.foldr (fun x a => addAt a d x) (fun _ => Packed.empty base)

theorem populate_ok (base : V) (d : V → ℕ) (xs : List V) (nd : xs.Nodup) :
    Ok (populate base d xs) xs.toFinset d := by
  induction xs with
  | nil =>
    intro i
    simpa [populate,groups,support] using Packed.empty_valid base d
  | cons x xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons]
    exact (ih rest).add (by simpa using out)

def deleteRows (a : Index V) (d : V → ℕ) (xs : List V) : Index V :=
  xs.foldl (fun a x => delAt a d x) a

theorem Ok.delete (ok : Ok a S d) (xs : List V) (nd : xs.Nodup) (sub : xs.toFinset ⊆ S) :
    Ok (deleteRows a d xs) (S \ xs.toFinset) d := by
  induction xs generalizing a S with
  | nil => simpa [deleteRows] using ok
  | cons x xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,insert_subset_iff] at sub
    have sm : xs.toFinset ⊆ S.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun e => out (List.mem_toFinset.mp (e ▸ hy)),sub.2 hy⟩
    have h : S \ (x::xs).toFinset = S.erase x \ xs.toFinset := by
      ext y
      simp only [mem_sdiff,List.toFinset_cons,mem_insert,mem_erase]
      tauto
    rw [h]
    exact ih (ok.del sub.1) rest sm

variable [Fintype V] {s : State V} {e : V × V} {G : Graph V} {b : ℕ}

theorem Ok.maintain (ok : Ok a (vertices s b) d)
    (he : e ∈ State.successes G s b) (xs : List V) (nd : xs.Nodup)
    (members : xs.toFinset = leaving s b e) :
    Ok (deleteRows a d xs) (vertices (s.merge e) b) d := by
  rw [update he,← members]
  exact ok.delete xs nd (by rw [members]; exact subset_before _ _ _)

end Spanning.Sampling
