import TableRunResult
open Finset
namespace GraphRegularity.TableRun
open Loops GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [DecidableEq V]

def marked (B : V × V → ℚ) (i : V) :=
  decide (0 < ∑ j : V, if B (i,j) = 1 then 1 else 0)

def padList (B : V × V → ℚ) (xs : List V) :=
  let a := xs.filter (marked B)
  let z := xs.filter fun i => !(marked B i)
  (allSides a).flatMap fun S =>
    (List.range (Fintype.card V + 1)).map fun k => S ∪ (z.take k).toFinset

/-- Both filters read n entries per vertex, followed by one integer comparison. -/
def padQuery (B : V × V → ℚ) (xs : List V) (ok : ℕ → Bool) (b : Bool) :=
  let p := scan B ok b (padList B xs)
  (p.1,p.2 + 2*xs.length*(Fintype.card V+1))

variable {B : V × V → ℚ} {A : Mat V}
variable (xs : List V) (hn : xs.Nodup) (hu : xs.toFinset = univ)
variable (ha : ∀ p, (B p:ℝ) = A p)
include hu ha

theorem sets :
    (xs.filter (marked B)).toFinset = active A ∧
    (xs.filter fun i => !(marked B i)).toFinset = (active A)ᶜ := by
  have h (i) : marked B i ↔ i ∈ active A := by
    simp only [marked,decide_eq_true_eq,active,mem_filter,mem_univ,true_and]
    rw [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp [← ha]
    apply exists_congr
    intro j
    have e : (B (i,j):ℝ) = 1 ↔ B (i,j) = 1 := by exact_mod_cast Iff.rfl
    rw [e]
    split <;> simp_all
  have k (i : V) : i ∈ xs := List.mem_toFinset.mp (hu.symm ▸ mem_univ _)
  constructor <;> ext i <;> simp [k,h]
  rw [← h]; simp

include hn
theorem padLength : (padList B xs).length = DPTime.generated A := by
  let a := xs.filter (marked B)
  have e : a.toFinset = active A := (sets xs hu ha).1
  have g := List.toFinset_card_of_nodup (hn.filter (marked B))
  change a.toFinset.card = a.length at g
  rw [e] at g
  simp [padList,List.length_flatMap,all_length,DPTime.generated,g,a]

theorem padCovers (bin : Binary A) (S : Finset V) :
    ∃ T ∈ padList B xs, T.card = S.card ∧ Dynamic.score A T = Dynamic.score A S := by
  let a := xs.filter (marked B)
  let z := xs.filter fun i => !(marked B i)
  have ea : a.toFinset = active A := (sets xs hu ha).1
  have ez : z.toFinset = (active A)ᶜ := (sets xs hu ha).2
  have nz : z.Nodup := hn.filter _
  let k := (S \ active A).card
  have hk : k ≤ z.length := by
    rw [← List.toFinset_card_of_nodup nz,ez]
    exact card_le_card (fun i h => mem_compl.mpr (mem_sdiff.mp h).2)
  let W := (z.take k).toFinset
  have sw : W ⊆ (active A)ᶜ := by
    rw [← ez]
    exact fun _ h => List.mem_toFinset.mpr (List.take_subset _ _ (List.mem_toFinset.mp h))
  have nw : (z.take k).Nodup := (List.nodup_append.mp
    (show (z.take k ++ z.drop k).Nodup by rwa [List.take_append_drop])).1
  have cw : W.card = k := by rw [show W = _ from rfl,List.toFinset_card_of_nodup nw,List.length_take,min_eq_left hk]
  have sa : S ∩ active A ⊆ a.toFinset := by rw [ea]; exact inter_subset_right
  have lt : k < Fintype.card V + 1 := Nat.lt_succ_of_le (card_le_univ _)
  refine ⟨(S ∩ active A) ∪ W,List.mem_flatMap.mpr ⟨_,all_mem a _ sa,
    List.mem_map.mpr ⟨k,List.mem_range.mpr lt,rfl⟩⟩,?_,?_⟩
  · have dis : Disjoint (S ∩ active A) W := disjoint_left.mpr fun _ h g =>
      (mem_compl.mp (sw g)) (mem_inter.mp h).2
    rw [card_union_of_disjoint dis,cw]
    exact card_inter_add_card_sdiff _ _
  · apply on_active bin
    intro i hi
    have no : i ∉ W := fun h => mem_compl.mp (sw h) hi
    simp [hi,no]

theorem padExact (bin : Binary A) (ok : ℕ → Bool) (b : Bool) (S : Finset V) (hs : ok S.card) :
    let T := (padQuery B xs ok b).1
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) := by
  obtain ⟨U,hu,hc,he⟩ := padCovers xs hn hu ha bin S
  have ans := scan_ok B ok b _ U hu (hc.symm ▸ hs)
  have h := Rat.cast_le (K := ℝ) |>.mpr ans.2
  rw [DPTime.score_transfer ha,DPTime.score_transfer ha,he] at h
  exact ⟨ans.1,h⟩

end GraphRegularity.TableRun
