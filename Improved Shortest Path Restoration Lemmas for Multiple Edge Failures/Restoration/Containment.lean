import Restoration.Lower

/-! Lemma 14 as stated for arbitrary containing paths. A path may
follow the indicated half-arc forward or backward. The surrounding
path is unconstrained and need not be a subpath of the outer chain. -/

namespace Restoration
namespace Path
variable {V E : Type} [DecidableEq E] {G : Graph V E}

/-- Both the endpoints and every edge in the segment agree, allowing
reversed order. The surrounding path may take any route. -/
def Contains (p q : Path G) (a m : ℕ) : Prop :=
  ∃ x, x + m ≤ p.n ∧
    ((p.atV x = q.atV a ∧ p.atV (x+m) = q.atV (a+m) ∧
      ∀ i < m, p.link (x+i) = q.link (a+i)) ∨
     (p.atV x = q.atV (a+m) ∧ p.atV (x+m) = q.atV a ∧
      ∀ i < m, p.link (x+(m-1-i)) = q.link (a+i)))

omit [DecidableEq E] in
theorem width_count (p : Path G) (u : UnitWeights G) (x m : ℕ) (h : x + m ≤ p.n) :
    p.width x (x+m) = (m : ℝ) := by
  induction m with
  | zero => simp [width]
  | succ m ih =>
    have prev := ih (by omega)
    unfold width at prev ⊢
    rw [Nat.add_succ, p.unit_step u (by omega), Nat.cast_succ]
    linarith

theorem Contains.transfer {p q : Path G} {a m t : ℕ} (c : p.Contains q a m)
    (u : UnitWeights G) (top : a+m ≤ q.n) (rep : p.Replacement t 0 p.n) :
    q.Replacement t a (a+m) := by
  obtain ⟨x, hx, dir⟩ := c
  obtain ⟨D, hd, h⟩ := rep
  have sub := h.sub (Nat.zero_le x) (Nat.le_add_right x m) hx le_rfl
  have len := (p.width_count u x m hx).trans (q.width_count u a m top).symm
  have b := sub.2
  rw [len] at b
  refine ⟨D, hd, ?_, ?_⟩
  · intro j lo hi
    have jj : a + (j-a) = j := by omega
    rcases dir with ⟨_,_,edges⟩ | ⟨_,_,edges⟩
    · have e := edges (j-a) (by omega)
      rw [jj] at e
      rw [← e]
      exact sub.1 _ (by omega) (by omega)
    · have e := edges (j-a) (by omega)
      rw [jj] at e
      rw [← e]
      exact sub.1 _ (by omega) (by omega)
  · rcases dir with ⟨s,e,_⟩ | ⟨s,e,_⟩
    · rw [s,e] at b
      exact b
    · rw [s,e] at b
      exact b.rev

end Path

namespace Gadget

/-- Lemma 14, page 9, with the host path quantified independently. -/
theorem lemma14_any {k r z t : ℕ} (p : Path (net k r).graph) (hz : z < 2*k)
    (c : p.Contains (net k r).outer (z*(2*span r)) (2*span r))
    (rep : p.Replacement t 0 p.n) : r ≤ t+1 := by
  have top : (z+1)*(2*span r) ≤ (net k r).outer.n := by
    rw [length_eq]
    exact Nat.mul_le_mul_right _ hz
  have eq : (z+1)*(2*span r) = z*(2*span r) + 2*span r := by
    rw [Nat.add_mul, Nat.one_mul]
  apply lemma14 hz le_rfl le_rfl top
  rw [eq] at top ⊢
  exact c.transfer (fun _ => rfl) top rep

end Gadget
end Restoration
