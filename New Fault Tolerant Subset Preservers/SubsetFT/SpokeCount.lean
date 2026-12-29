import SubsetFT.SpokeTree
import SubsetFT.RectangleInput
namespace SubsetFT.ExactSpokes
open Scale Review
variable {n M k : Nat} {d : Bool} {s t i a b v : Fin M} {H : Rel M}

def leaves (n k : Nat) := Comb.tailSet (show k ≤ n+k by omega)

theorem targets (n k : Nat) : (leaves n k).Nodup ∧ (leaves n k).length = k ∧
    ∀ t, t ∈ leaves n k ↔ n ≤ t.val := by
  simpa [leaves] using Comb.tail_spec (show k ≤ n+k by omega)

def root (hn : 0 < n) (k : Nat) : Fin (n+k) := ⟨0,by omega⟩

def spoke (e : Fin n × Fin k) : Fin (n+k) × Fin (n+k) :=
  (⟨e.1.val,by omega⟩,⟨n+e.2.val,by omega⟩)

def allSpokes (n k : Nat) : Edges (n+k) :=
  (cross (List.finRange n) (List.finRange k)).map spoke

theorem distinct (n k : Nat) :
    (allSpokes n k).Nodup ∧ (allSpokes n k).length = n*k := by
  refine ⟨?_,by simp [allSpokes,cross_len]⟩
  unfold allSpokes List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (Attach.Box.cross_nd n k)
  intro x y ne h
  apply ne
  simpa [spoke,Prod.ext_iff,Fin.ext_iff] using h

/-- L980–982. Each of the nσ actual spokes is mandatory, also when
an undirected covering list writes any of them in reverse order. -/
theorem count (hn : 0 < n) {J : Rel (n+k)}
    (pr : Preserves (graph n d) J (weight n) (rootPairs (root hn k) (leaves n k))
      (single d true)) :
    (∀ i t, i.val < n → t ∈ leaves n k → J i t) ∧ AtLeast d J (n*k) := by
  have all : ∀ i t, i.val < n → t ∈ leaves n k → J i t := by
    intro i t hi ht
    exact forced (s := root hn k) rfl hi (((targets n k).2.2 t).mp ht) pr ⟨rfl,ht⟩
  refine ⟨all,?_⟩
  intro D cov
  have sub : allSpokes n k ⊆ D.map Comb.normEdge := by
    intro e h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    have left : (spoke z).1.val < n := z.1.isLt
    have right : n ≤ (spoke z).2.val := Nat.le_add_right _ _
    have member := ((targets n k).2.2 _).mpr right
    rcases cov (all _ _ left member) with f|⟨_,f⟩
    · exact List.mem_map.mpr ⟨_,f,ite_eq_left (show (spoke z).1.val ≤ (spoke z).2.val by omega)⟩
    · exact List.mem_map.mpr ⟨_,f,ite_eq_right (show ¬ (spoke z).2.val ≤ (spoke z).1.val by omega)⟩
  have h := (distinct n k).1.length_le_of_subset sub
  rwa [(distinct n k).2,List.length_map] at h

end SubsetFT.ExactSpokes
