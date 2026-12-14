import OnlineReachabilityPreservers.LiteralCompletion
import OnlineReachabilityPreservers.WideGrowth

/-! Pass from indexed input to a competitor with exactly the prescribed
number of distinct paths using the additional vertices only. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Above
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p v t k : ℕ}

abbrev Rows (n p : ℕ) := Fin p → List (Fin n)
def mass (rows : Rows n p) := ∑ i, (rows i).length

def Valid (k : ℕ) (rows : Rows n p) : Prop :=
  (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) k

def Distinct (rows : Rows n p) : Prop :=
  Function.Injective rows ∧ ∀ i, rows i ≠ []

theorem complete (four : 4 ≤ k) (rows : Rows n p) (legal : Valid k rows)
    (vn : n ≤ v) (pt : p ≤ t) (room : 4*t ≤ (v-n)^2) :
    ∃ out : Rows v t, Valid k out ∧ Distinct out ∧ mass rows ≤ mass out := by
  let S := univ.filter fun i => 2 ≤ (rows i).length
  let e := S.orderEmbOfFin rfl
  let kept := rows ∘ e
  have nd (i) := legal.1 (e i)
  have free : BridgeFree (Before kept) k := fun _ h =>
    ⟨fun b => (legal.2 h).false (b.mapPaths e e.injective (fun _ _ _ u => u))⟩
  have long (i) : 2 ≤ (kept i).length :=
    (mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2
  have inj := nontrivial_halfFree_paths_injective (paths:=kept) nd long (by omega) free.halfFree
  have fit : S.card ≤ p := by simpa using card_le_univ S
  have good (i) : kept i ≠ [] ∧ (kept i).Nodup := by
    refine ⟨fun h => ?_,nd i⟩
    have := long i
    simp [h] at this
  obtain ⟨out,dist,valid,ok,total⟩ := literal_completion (half:=false) (k:=k) kept inj
    good free vn (fit.trans pt) (by omega)
  refine ⟨out,⟨fun i => (valid i).2,ok⟩,⟨dist,fun i => (valid i).1⟩,le_trans ?_ total⟩
  have small : (∑ i ∈ Sᶜ, (rows i).length) ≤ p-S.card := calc
    _ ≤ ∑ _i ∈ Sᶜ, 1 := sum_le_sum fun i hi => by
      have : i ∉ S := mem_compl.mp hi
      simp [S] at this
      omega
    _ = _ := by simp [card_compl]
  have eq : (∑ i ∈ S, (rows i).length) = ∑ i, (kept i).length := by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl,sum_map]
    rfl
  unfold mass
  rw [← sum_add_sum_compl S,eq]
  omega

end OnlineReachabilityPreservers.Above
