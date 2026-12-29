import Better.CoverLimit
namespace Better.Balls.Strip
open Finset
variable {l w r : ℕ} {p : Bool}

abbrev Node (l w : ℕ) := Fin (l+1) × Fin w

/-- Each layer is a clique. Consecutive layers have a complete join
when p is true, and only matching edges when p is false. -/
def net (p : Bool) (l w : ℕ) : SimpleGraph (Node l w) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    ((x.1.val+1 = y.1.val ∨ y.1.val+1 = x.1.val) ∧ (p = true ∨ x.2 = y.2))
  symm := ⟨by
    rintro x y (⟨h,k⟩|⟨h,k⟩)
    · exact .inl ⟨h.symm,Ne.symm k⟩
    exact .inr ⟨h.symm,k.imp id Eq.symm⟩⟩
  loopless := ⟨by rintro x (⟨_,h⟩|⟨h,_⟩); exact h rfl; omega⟩

variable {x y : Node l w}

theorem movement (le : (net p l w).edist x y ≤ r) :
    x.1.val ≤ y.1.val + r ∧ y.1.val ≤ x.1.val + r ∧
    (p = false → x.2 ≠ y.2 → x.1.val < y.1.val + r ∧ y.1.val < x.1.val + r) := by
  obtain ⟨n,eq,hn⟩ := ENat.le_natCast_iff.mp le
  obtain ⟨t⟩ := walk_of_edist eq
  have bound (i : ℕ) (hi : i ≤ n) :
      x.1.val ≤ (t.atV i).1.val + i ∧ (t.atV i).1.val ≤ x.1.val + i ∧
      (p = false → x.2 ≠ (t.atV i).2 →
        x.1.val < (t.atV i).1.val + i ∧ (t.atV i).1.val < x.1.val + i) := by
    induction i with
    | zero => simp [t.first]
    | succ i ih =>
      obtain ⟨a,b,c⟩ := ih (by omega)
      rcases (show (net p l w).Adj _ _ from mem_arcs.mp (t.step i hi)) with ⟨same,_⟩|⟨step,lane⟩
      · rw [← same]
        omega
      refine ⟨by omega,by omega,?_⟩
      intro hp diff
      have stay := lane.resolve_left (by simp [hp])
      have := c hp (by rwa [stay])
      omega
  have h := bound n le_rfl
  rw [t.last] at h
  exact ⟨by omega,by omega,fun hp d => by have := h.2.2 hp d; omega⟩

def march (x y : Node l w) (lane : p = true ∨ x.2 = y.2)
    (lt : x.1.val < y.1.val) :
    Walk (arcs (net p l w)) x y (y.1.val-x.1.val) where
  atV i := (Layers.layer l (x.1.val+i), if i = 0 then x.2 else y.2)
  first := Prod.ext (Fin.ext (by simp only [Layers.layer]; omega)) (by simp)
  last := Prod.ext (Fin.ext (by simp only [Layers.layer]; omega)) (by simp [show y.1.val-x.1.val ≠ 0 by omega])
  step i hi := by
    apply mem_arcs.mpr
    right
    refine ⟨Or.inl ?_,?_⟩
    · simp only [Layers.layer]; omega
    rcases lane with h|h
    · exact Or.inl h
    exact Or.inr (by simp [h])

theorem forward (lane : p = true ∨ x.2 = y.2) (lt : x.1.val < y.1.val) :
    (net p l w).edist x y ≤ ↑(y.1.val-x.1.val) :=
  walk_bound (fun _ _ e => mem_arcs.mp e) (march x y lane lt)

theorem nearby (hr : 0 < r) (a : x.1.val ≤ y.1.val+r) (b : y.1.val ≤ x.1.val+r)
    (c : p = true ∨ x.2 = y.2 ∨ (x.1.val < y.1.val+r ∧ y.1.val < x.1.val+r)) :
    (net p l w).edist x y ≤ r := by
  have same (u v : Node l w) (h : u.1 = v.1) : (net p l w).edist u v ≤ ↑(1:ℕ) := by
    by_cases e : u.2 = v.2
    · rw [Prod.ext h e]; simp
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr (show (net p l w).Adj u v from .inl ⟨h,e⟩)]
    simp
  rcases lt_trichotomy x.1.val y.1.val with lt|eq|lt
  · by_cases easy : p = true ∨ x.2 = y.2
    · exact (forward easy lt).trans (ENat.natCast_le_natCast.mpr (by omega))
    have t := (or_assoc.mpr c).resolve_left easy
    exact combine (same x (x.1,y.2) rfl) (forward (.inr rfl) lt) (by dsimp; omega)
  · exact (same x y (Fin.ext eq)).trans (ENat.natCast_le_natCast.mpr hr)
  rw [SimpleGraph.edist_comm]
  by_cases easy : p = true ∨ y.2 = x.2
  · exact (forward easy lt).trans (ENat.natCast_le_natCast.mpr (by omega))
  have t := (or_assoc.mpr c).resolve_left (fun h => easy (h.imp id Eq.symm))
  exact combine (same y (y.1,x.2) rfl) (forward (.inr rfl) lt) (by dsimp; omega)

theorem connected (p : Bool) (l w : ℕ) (hw : 0 < w) : (net p l w).Connected := by
  let _ : Nonempty (Node l w) := ⟨⟨0,by omega⟩,⟨0,hw⟩⟩
  refine ⟨fun x y => SimpleGraph.edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (by simp) (nearby (r := l+1) (by omega) (by omega) (by omega)
      (.inr (.inr (by omega)))))⟩
end Better.Balls.Strip
