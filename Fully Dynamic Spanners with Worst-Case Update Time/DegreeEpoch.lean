import DegreeSuccess
namespace DynamicSpanners.Density
open Finset
variable {α : Type*} [DecidableEq α]

/-- Specification of the uncopied suffix of the old list. New arrivals
are prepended before the cursor, so they are never in this suffix. -/
def rest (p : List α) (del : Option α) : List α :=
  match del with
  | none => p
  | some e => p.erase e

def advance (p : List α) (del : Option α) := (rest p del).drop 8

theorem suffix_step {p : List α} (nd : p.Nodup) {F C : Finset α}
    (sub : p.toFinset ⊆ F) (eq : C = F \ p.toFinset) (del : Option α) (add : Option α)
    (fresh : ∀ e ∈ add, e ∉ F) :
    let applyEdit := fun (T : Finset α) => (T \ del.toFinset) ∪ add.toFinset
    let q := advance p del
    let batch := ((rest p del).take 8).toFinset
    q.Nodup ∧ q.toFinset ⊆ applyEdit F ∧ batch.card ≤ 8 ∧
    applyEdit C ∪ batch = applyEdit F \ q.toFinset := by
  intro applyEdit q batch
  have nr : (rest p del).Nodup := by
    cases del with
    | none => exact nd
    | some e => exact nd.erase _
  have er : (rest p del).toFinset = p.toFinset \ del.toFinset := by
    cases del with
    | none => simp [rest]
    | some e =>
      ext x
      simp [rest, List.Nodup.mem_erase_iff nd, and_comm]
  have split : batch ∪ q.toFinset = p.toFinset \ del.toFinset := by
    rw [← er]
    unfold batch q advance
    rw [←List.toFinset_append,List.take_append_drop]
  have dis : ∀ x ∈ batch, x ∉ q.toFinset := by
    have t := (List.nodup_append.mp (show ((rest p del).take 8 ++ q).Nodup by
      unfold q advance;rw [List.take_append_drop]; exact nr)).2.2
    exact fun _ a b => t _ (List.mem_toFinset.mp a) _ (List.mem_toFinset.mp b) rfl
  have l : batch.card ≤ 8 :=
    (List.toFinset_card_le _).trans (by simp)
  refine ⟨nr.drop,?_,l,?_⟩
  · intro x m
    have a := mem_union_right batch m
    rw [split] at a
    exact mem_union_left _ (sdiff_subset_sdiff sub (Subset.refl _) a)
  · ext x
    have u : x ∈ batch ∨ x ∈ q.toFinset ↔ x ∈ p.toFinset ∧ x ∉ del.toFinset := by
      rw [←mem_union,split,mem_sdiff]
    have v := @sub x
    have w := dis x
    have z : x ∈ add.toFinset → x ∉ F := fun a => fresh x (by simpa using a)
    simp only [applyEdit,eq,mem_union,mem_sdiff]
    grind

theorem drain_suffix (p : List α) (xs : List (Option α))
    (t : duration p.length ≤ xs.length) : xs.foldl advance p = [] := by
  have drop_bound (ys : List (Option α)) (l : List α) :
      (ys.foldl advance l).length ≤ l.length - 8*ys.length := by
    induction ys generalizing l with
    | nil => simp
    | cons d ds ih =>
      have b : (rest l d).length ≤ l.length := by
        cases d with
        | none => exact le_rfl
        | some e => exact List.length_erase_le
      have u := ih (advance l d)
      simp only [advance,List.length_drop] at u
      simp only [List.foldl_cons,List.length_cons,advance]
      omega
  have := drain p.length
  have := drop_bound xs p
  exact List.length_eq_zero_iff.mp (by omega)
end DynamicSpanners.Density
