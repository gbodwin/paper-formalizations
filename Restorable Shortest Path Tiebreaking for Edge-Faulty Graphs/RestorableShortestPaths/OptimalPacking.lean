import RestorableShortestPaths.ConvergingPacking
import RestorableShortestPaths.LowFailures

/-! # Packing actual graph-optimal long terminal segments -/

namespace RestorableShortestPaths.Preferred

variable {V I W : Type*} {G : Graph V} {t s : V} {w : Arc V → W}
    [Lean.Grind.AddCommMonoid W] [LE W] [Std.IsPreorder W] [Lean.Grind.OrderedAdd W]

def backwards (p : Route V) := (p.map Prod.fst).reverse

theorem clipped {p : Route V} (h : Opt G w s t p) (i : Fin (backwards p).length) :
    ∃ q, Opt G w (backwards p)[i] t q ∧ backwards q = (backwards p).take (i.val+1) := by
  induction p generalizing s with
  | nil => exact Fin.elim0 i
  | cons e p ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨rfl,ha,hw⟩ := h.shortest.walk.uncons
    have tail := h.right (Walk.single ha) hw
    have hb : backwards ((s,y)::p) = backwards p++[s] := by simp [backwards]
    obtain ⟨j,hj⟩ := i
    by_cases hl : j < (backwards p).length
    · obtain ⟨q,hq,he⟩ := ih tail ⟨j,hl⟩
      refine ⟨q,?_,?_⟩
      · convert! hq using 1
        change (backwards ((s,y)::p))[j] = (backwards p)[j]
        simp only [hb,List.getElem_append_left hl]
      · rw [he]
        change (backwards p).take (j+1) = (backwards ((s,y)::p)).take (j+1)
        rw [hb,List.take_append_of_le_length hl]
    · have hi := hj
      rw [hb,List.length_append,List.length_singleton] at hi
      have hh : j=(backwards p).length := by omega
      refine ⟨(s,y)::p,?_,?_⟩
      · convert! h using 1
        change (backwards ((s,y)::p))[j] = s
        simp only [hb,hh,List.getElem_append_right (Nat.le_refl _),Nat.sub_self]
        rfl
      · change backwards ((s,y)::p) = (backwards ((s,y)::p)).take (j+1)
        apply Eq.symm
        apply List.take_of_length_le
        simp [hb,hh]

theorem optimal_converges (p : I → Route V) (s : I → V) (opt : ∀ i, Opt G w (s i) t (p i)) :
    Converge (fun i => backwards (p i)) := by
  intro i j u v he
  obtain ⟨q,hq,hu⟩ := clipped (opt i) u
  obtain ⟨r,hr,hv⟩ := clipped (opt j) v
  change (backwards (p i))[u] = (backwards (p j))[v] at he
  rw [he] at hq
  exact hu.symm.trans ((congrArg backwards (hq.eq hr)).trans hv)

theorem optimal_nearby [Fintype V] (p : I → Route V) (s : I → V)
    (opt : ∀ i, Opt G w (s i) t (p i)) (L : Nat) (hL : 0 < L)
    (hl : ∀ i, L*L ≤ (p i).length) :
    (nearby (fun i => backwards (p i)) L).card*L ≤ Fintype.card V :=
  nearby_packing (optimal_converges p s opt) hL (fun i => by simpa [backwards] using hl i)

end RestorableShortestPaths.Preferred

