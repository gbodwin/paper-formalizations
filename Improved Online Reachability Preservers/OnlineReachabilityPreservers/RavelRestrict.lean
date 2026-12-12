import OnlineReachabilityPreservers.RavelScale

/-! Deletion can only reduce the available comparisons. A change in
width can separate more destinations, accounted for by their residues. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
variable {n p L W C : ℕ} {rows kept : Fin p → List (Fin n)} {i : Fin p} {x : Fin n}

theorem restricted (pos : 0 < L) (wide : 0 < W) (scale : L ≤ 2*C*W)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) :
    width kept W i x ≤ (4*C+1)*width rows L i x := by
  apply width_le
  intro s m
  let tag (a : Fin n × Fin n) := destination kept W i a % (4*C+1)
  have mem (a) (h : a ∈ s) : a.2 ∈ kept i := by
    obtain ⟨_,_,_,_,_,_,_,end'⟩ := m.via a h
    exact end'.1.1
  have maps : (s : Set _).MapsTo tag (range (4*C+1)) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  rw [card_eq_sum_card_fiberwise maps]
  have eq : (4*C+1)*width rows L i x = ∑ _ ∈ range (4*C+1), width rows L i x := by simp
  rw [eq]
  apply sum_le_sum
  intro r _
  apply le_width
  constructor
  · exact fun a ha => (m.via a (mem_filter.mp ha).1).lift ss sub
  · exact m.left.mono fun _ h => (mem_filter.mp h).1
  intro a ha b hb same
  obtain ⟨ma,ta⟩ := mem_filter.mp ha
  obtain ⟨mb,tb⟩ := mem_filter.mp hb
  exact m.right ma mb (residue pos wide scale (sub i) (ss i) (mem a ma) (mem b mb) same
    (ta.trans tb.symm))

end OnlineReachabilityPreservers.Ravel
