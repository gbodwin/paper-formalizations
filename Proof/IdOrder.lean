import IdMachine
namespace LightEFTSpanners.NativeWeighted.Layers.Rows
open Finset Raw
open scoped NNReal
variable {n m q b : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A : Ids m}
def sorted (d : Rows n m) (A : Ids m) :=
  ((List.finRange m).filter (fun e => decide (e ∈ A))).mergeSort
    (fun e j => decide (d.cost j ≤ d.cost e))

theorem sorted_spec (hd : Represents d G w A b) :
    Order w A (d.sorted A) ∧ (d.sorted A).length ≤ m := by
  have hm (e) : e ∈ d.sorted A ↔ e ∈ A := by
    unfold sorted
    rw [(List.mergeSort_perm _ _).mem_iff]
    simp
  have hn : (d.sorted A).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr
    ((List.nodup_finRange _).filter _)
  refine ⟨⟨hm,hn,?_⟩,?_⟩
  · have hs := List.pairwise_mergeSort
      (le:=fun e j => decide (d.cost j ≤ d.cost e))
      (by intro a b c h₁ h₂;simp only [decide_eq_true_eq] at *;exact h₂.trans h₁)
      (by intro a b;simp only [Bool.or_eq_true,decide_eq_true_eq];exact le_total _ _)
      ((List.finRange m).filter (fun e => decide (e ∈ A)))
    apply hs.imp_of_mem
    intro i j hi hj h
    have h' : (d.cost j:ℝ) ≤ (d.cost i:ℝ) := by
      exact_mod_cast (show d.cost j ≤ d.cost i from of_decide_eq_true h)
    rw [hd.weight _ ((hm _).mp hj),hd.weight _ ((hm _).mp hi)] at h'
    exact_mod_cast h'
  · rw [← List.toFinset_card_of_nodup hn]
    exact (card_le_univ _).trans (by simp)

theorem full_cost (hd : Represents d G w A b) (hq : m ≤ q) :
    totalWeight w A = minimumPreserverWeight G w A q := by
  obtain ⟨B,hb,he,_⟩ := minimumPreserverWeight_attained G w A q
  have hs : A ⊆ B := by
    intro e he'
    by_contra hn
    have hl := hd.link e he'
    have hc : B.card ≤ q := (card_le_univ B).trans (by simpa using hq)
    obtain ⟨r⟩ := hb.2 B hc ⟨_,hl.left_mem⟩ ⟨_,hl.right_mem⟩ ⟨.cons e hl he' hn (.nil _)⟩
    have eq {u v : G.vertexSet} (p : Walk G B B u v) : u.val = v.val := by
      cases p with
      | nil => rfl
      | cons a _ ha hf _ => exact (hf ha).elim
    exact hd.distinct _ he' (eq r)
  exact (congrArg (totalWeight w) (Subset.antisymm hs hb.1)).trans he

theorem dimensions (hd : Represents d G w A b) (ha : A.Nonempty) (q : ℕ) :
    q+2 < n*(m+2*q+1) := by
  obtain ⟨e,he⟩ := ha
  have hn : 2 ≤ n := by
    have hx := hd.distinct e he
    have hxy : (d.x e).val ≠ (d.y e).val := fun h => hx (Fin.ext h)
    omega
  have hm := e.isLt
  exact lt_of_lt_of_le (by omega : q+2 < 2*(m+2*q+1)) (Nat.mul_le_mul_right _ hn)
end LightEFTSpanners.NativeWeighted.Layers.Rows
