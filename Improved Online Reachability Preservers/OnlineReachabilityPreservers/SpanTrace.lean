import OnlineReachabilityPreservers.DetourWalk
import OnlineReachabilityPreservers.RiverSplit
import OnlineReachabilityPreservers.DetourLayer

/-! Project a bridge to a sequence of block labels on the original rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

def block (rows : Fin p → List (Fin n)) (W : ℕ) (i : Fin p) (x : Fin n) :=
  (rows i).idxOf x / W

def Cross (rows : Fin p → List (Fin n)) (W : ℕ) (i : Fin p) (x : Fin n) (d : ℕ) : Prop :=
  ∃ y a, Route rows x y a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ d ∧
    y ∈ rows i ∧ block rows W i y < block rows W i x

def Supply (rows : Fin p → List (Fin n)) (W g : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ i x, x ∈ T i → ∀ d ≤ 2*g+7, Cross rows W i x d → ∀ R t, t ∈ T R →
    ∃ y a, Route rows t y a ∧ a.Nodup ∧ R ∉ a ∧ a.length ≤ d ∧
      y ∈ rows R ∧ block rows W R y < block rows W R t ∧ ∀ j ∈ a, T j = ∅

/-- A return using only paths that are still active. -/
def ActiveCross (rows : Fin p → List (Fin n)) (W : ℕ) (T : Fin p → Finset (Fin n))
    (i : Fin p) (x : Fin n) (d : ℕ) : Prop :=
  ∃ y a, Route rows x y a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ d ∧
    y ∈ rows i ∧ block rows W i y < block rows W i x ∧ ∀ j ∈ a, (T j).Nonempty

/-- The first reserve avoids all live paths. The second uses only
live paths which were subsequently removed. -/
def Double (rows : Fin p → List (Fin n)) (W g : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∃ U : Fin p → Finset (Fin n), (∀ i, T i ⊆ U i) ∧ Supply rows W (g+1) U ∧
    ∀ i x, x ∈ T i → ActiveCross rows W T i x (g+3) → ∀ R t, t ∈ T R →
      ∃ y a, Route rows t y a ∧ a.Nodup ∧ R ∉ a ∧ a.length ≤ g+3 ∧
        y ∈ rows R ∧ block rows W R y < block rows W R t ∧
        ∀ j ∈ a, (U j).Nonempty ∧ T j = ∅

structure Trace (rows : Fin p → List (Fin n)) (W k g : ℕ) (T : Fin p → Finset (Fin n)) where
  l : ℕ
  v : ℕ → Fin n
  r : ℕ → Fin p
  R : Fin p
  supply : Supply rows W g T
  extra : 2*g+12 < k → Double rows W g T
  small : l+1 ≤ k
  river : Before rows R (v 0) (v l)
  ends : block rows W R (v 0) = block rows W R (v l)
  endT : v l ∈ T R
  startT : v 0 ∈ T R
  step : ∀ j < l, Before rows (r j) (v j) (v (j+1))
  hit : ∀ j < l, v (j+1) ∈ T (r j)
  same : ∀ j < l, block rows W (r j) (v j) = block rows W (r j) (v (j+1))
  apart : ∀ a b, a < b → b < l → r a = r b →
    block rows W (r a) (v a) ≠ block rows W (r a) (v b)
  diff : ∀ j < l, r j = R → block rows W R (v j) ≠ block rows W R (v 0)

structure Clean (rows : Fin p → List (Fin n)) (k g : ℕ) : Prop where
  unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y
  cycle : NoCycle rows (g+2)
  free : BridgeFree (Before rows) k
  low : g+7 ≤ k
  high : k ≤ 2*g+13

theorem Clean.walk_free (h : Clean rows k g) : NoShortOtherRowWalk rows (g+7) :=
  h.cycle.noWalk (by omega) (fun _ le => h.free (le.trans h.low))

namespace Trace
variable (w : Trace rows W k g T) (h : Clean rows k g)

theorem segment {a b : ℕ} (ab : a ≤ b) (bl : b ≤ w.l) :
    Route rows (w.v a) (w.v b) (List.ofFn fun j : Fin (b-a) => w.r (a+j.val)) := by
  have s := Route.segment w.v w.r a (b-a) (rows := rows) fun j _ e => w.step j (by omega)
  rwa [Nat.add_sub_of_le ab] at s

include h in
theorem down {a b : ℕ} {P : Fin p} (ab : a ≤ b) (bl : b ≤ w.l)
    (x : w.v a ∈ rows P) (y : w.v b ∈ rows P)
    (ne : block rows W P (w.v a) ≠ block rows W P (w.v b))
    (off : ∀ j, a ≤ j → j < b → w.r j ≠ P) :
    2 ≤ b-a ∧ (b-a ≤ g+6 → block rows W P (w.v b) < block rows W P (w.v a)) := by
  have different : w.v a ≠ w.v b := fun e => ne (congrArg _ e)
  have two : 2 ≤ b-a := by
    by_contra! bad
    have e : b = a+1 := by by_contra e; exact different (congrArg w.v (by omega))
    subst b
    have step := w.step a (by omega)
    exact different (h.unique (off a le_rfl (by omega)) step.1 x step.2.1 y)
  refine ⟨two, fun short => ?_⟩
  have walk : OtherRowWalk rows P (w.v a) (w.v b) (b-a) :=
    ⟨fun i => w.v (a+i),fun i => w.r (a+i),rfl,congrArg w.v (by omega),fun j hj =>
      ⟨off _ (by omega) (by omega),by simpa only [Nat.add_assoc] using w.step (a+j) (by omega)⟩⟩
  rcases listBefore_total (paths := rows) x y different with xy|yx
  · exact (h.walk_free (by omega) xy).false walk |>.elim
  exact lt_of_le_of_ne (Nat.div_le_div_right yx.2.2.le) ne.symm

end Trace
end OnlineReachabilityPreservers.Span
