import SubsetFT.Paper23
namespace SubsetFT.Suffix
open Rect Uniform Select
variable {n : Nat} {dir : Bool} {H : Rel n} {u v : Fin n}

def dense (dir : Bool) (n : Nat) : Rel n := fun i j =>
  if dir then i.val < j.val else i ≠ j

theorem admissible (dir : Bool) (n : Nat) : Regime dir (dense dir n) (unit n) := by
  cases dir with
  | false =>
    refine ⟨by simp,fun _ => ⟨?_,?_,fun _ _ => rfl⟩⟩
    · simp [dense]
    · intro i j e
      exact Ne.symm (show i ≠ j from e)
  | true =>
    refine ⟨?_,by simp⟩
    rintro _ i j e ⟨d,p⟩
    have mon : ∀ {s t b}, Walk (dense true n) (unit n) s t b → s.val ≤ t.val := by
      intro s t b q
      induction q with
      | nil => exact Nat.le_refl _
      | step _ h ih => exact Nat.le_trans ih (Nat.le_of_lt h)
    exact Nat.not_le_of_gt e (mon p)

theorem direct {d : Nat} (h : Walk H (unit n) u v d) (le : d ≤ 1) :
    u = v ∨ H u v := by
  cases h with
  | nil => exact .inl rfl
  | step q e =>
    cases q with
    | nil => exact .inr e
    | step => unfold unit at le;omega

/-- If all vertices are in the base set, even the intact queries force
a quadratic core, in a complete graph or a transitively oriented clique. -/
theorem quadratic (hn : 2 ≤ n) (W : Hit.V n) (all : ∀ x, x ∈ W)
    (keepAll : Preserves (dense dir n) H (unit n) (productPairs W W) (single true true))
    {D : Edges n} (cov : Covers dir H D) : n*n ≤ 9*D.length := by
  have h : n/2 ≤ n := by omega
  have sub : Comb.grid h ⊆ D.map Comb.normEdge := by
    intro e he
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    have lt : (Comb.row a).val < (Comb.col h b).val := by
      simp [Comb.row,Comb.col]; omega
    have ne : Comb.row a ≠ Comb.col h b := by omega
    have edge : dense dir n (Comb.row a) (Comb.col h b) := by
      unfold dense;split;exact lt;exact ne
    have demand := (keepAll.2 .ok trivial _ _ ⟨all (Comb.row a),all (Comb.col h b)⟩ 1).mp
    have arc : cut (dense dir n) .ok (Comb.row a) (Comb.col h b) := ⟨edge,trivial⟩
    obtain ⟨_,p,l⟩ := demand ⟨_,singleArc arc,Nat.le_refl _⟩
    have req := ((direct p l).resolve_left ne).1
    rcases cov req with g|⟨_,g⟩
    · exact List.mem_map.mpr ⟨_,g,by simp [Comb.normEdge,Nat.le_of_lt lt]⟩
    · exact List.mem_map.mpr ⟨_,g,by simp [Comb.normEdge,Nat.not_le_of_gt lt]⟩
  have len := (Comb.grid_spec h).1.length_le_of_subset sub
  rw [(Comb.grid_spec h).2,List.length_map] at len
  have lower := Comb.scale hn (Nat.le_refl n)
  rw [Nat.min_eq_right h] at lower
  exact Nat.le_trans lower (Nat.mul_le_mul_left 9 len)
end SubsetFT.Suffix
