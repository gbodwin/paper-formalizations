import OnlineReachabilityPreservers.ShoreRuns

/-! The two pairs of opposite corners in a split obstruction. Each
comparison away from the repeated path must stay within its own block.
All four comparisons must be present in the marked sublists. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings LastArc Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows out : Family n p} {i : Fin p} {w x y v : Fin n}

def Corners (src rows : Family n p) (W : ℕ) (i : Fin p) (w x y v : Fin n) :=
  ∃ j a b c z u, Triangle rows i j a x y z ∧ Jump rows i v w b c u ∧
    SixDistinct w x y v z u ∧ Step src rows W j y z ∧ Step src rows W a x z ∧
    Step src rows W b v u ∧ Step src rows W c u w ∧
    Before rows i y v ∧ Before rows i w x ∧
    block src W i w = block src W i x ∧ block src W i v = block src W i y

theorem Corners.lift (e : Corners src out W i w x y v)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (out i).Sublist (rows i)) :
    Corners src rows W i w x y v := by
  obtain ⟨j,a,b,c,z,u,t,⟨bc,bi,ci,_,_⟩,six,yz,xz,vu,uw,yv,wx,h,g⟩ := e
  have up {k r s} (e : Before out k r s) : Before rows k r s :=
    listBefore_of_sublist (ss k) (sub k) e
  exact ⟨j,a,b,c,z,u,⟨t.ij,t.ai,t.aj,up t.first,up yz.1,up xz.1⟩,
    ⟨bc,bi,ci,up vu.1,up uw.1⟩,six,⟨up yz.1,yz.2⟩,⟨up xz.1,xz.2⟩,
    ⟨up vu.1,vu.2⟩,⟨up uw.1,uw.2⟩,up yv,up wx,h,g⟩

abbrev Score (n p : ℕ) := Fin p → Fin n → ℕ

/-- Scores may be chosen separately at all positions, with either
endpoint allowed. Their admissible ranges use the unfiltered source. -/
def Between (src : Family n p) (W : ℕ) (f : Score n p) :=
  ∀ i x, min (left src W i x).val (right src W i x).val ≤ f i x ∧
    f i x ≤ max (left src W i x).val (right src W i x).val

noncomputable def side (src : Family n p) (W : ℕ) (i : Fin p) (x : Fin n) : Bool :=
  decide (left src W i x ≤ right src W i x)

noncomputable def shade (src : Family n p) (W : ℕ) (f : Score n p) (i : Fin p) (x : Fin n) :=
  (side src W i x, tint (block src W i x) (2^(f i x)))

/-- At a common shade, choose the diagonal directed from lower to higher
score. The first alternative moves right along the row, the second left. -/
def Diagonal (src rows : Family n p) (W : ℕ) (f : Score n p) (i : Fin p) (r s : Fin n) :=
  shade src W f i r = shade src W f i s ∧ f i r < f i s ∧
    ((side src W i r = true ∧ (∃ w y, Corners src rows W i w r y s) ∧
        block src W i r + 2^(f i r) ≤ block src W i s ∧
        block src W i s < block src W i r + 2^(f i s+1)) ∨
     (side src W i r = false ∧ (∃ x v, Corners src rows W i s x r v) ∧
        block src W i s + 2^(f i r) ≤ block src W i r ∧
        block src W i r < block src W i s + 2^(f i s+1)))

theorem strict_of_tint {a b h k : ℕ} (lo : a + 2^h ≤ b) (hi : b < a + 2^(k+1))
    (same : h = k → tint a (2^h) = tint b (2^k)) : h < k := by
  rcases lt_trichotomy h k with lt | eq | gt
  · exact lt
  · subst h
    rw [pow_succ,mul_comm _ 2] at hi
    exact (different (Nat.two_pow_pos _) lo hi (same rfl)).elim
  have := Nat.pow_le_pow_right (by decide : 0 < 2) gt
  omega

end OnlineReachabilityPreservers.Shore
