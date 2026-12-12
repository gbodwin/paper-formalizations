import OnlineReachabilityPreservers.RiverSplit
import OnlineReachabilityPreservers.DetourLayer

/-! Project a bridge to a sequence of block labels on the original rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

def block (rows : Fin p → List (Fin n)) (W : ℕ) (i : Fin p) (x : Fin n) :=
  (rows i).idxOf x / W

def Cross (rows : Fin p → List (Fin n)) (W : ℕ) (i : Fin p) (x : Fin n) (d : ℕ) : Prop :=
  ∃ y a, Route rows x y a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ d ∧
    y ∈ rows i ∧ block rows W i y < block rows W i x

def Supply (rows : Fin p → List (Fin n)) (W : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ i x, x ∈ T i → ∀ d ≤ 7, Cross rows W i x d → ∀ R t, t ∈ T R →
    ∃ y a, Route rows t y a ∧ a.Nodup ∧ R ∉ a ∧ a.length ≤ d ∧
      y ∈ rows R ∧ block rows W R y < block rows W R t ∧ ∀ j ∈ a, T j = ∅

structure Trace (rows : Fin p → List (Fin n)) (W k : ℕ) (T : Fin p → Finset (Fin n)) where
  l : ℕ
  v : ℕ → Fin n
  r : ℕ → Fin p
  R : Fin p
  supply : Supply rows W T
  small : l+1 ≤ k
  river : Before rows R (v 0) (v l)
  ends : block rows W R (v 0) = block rows W R (v l)
  endT : v l ∈ T R
  step : ∀ j < l, Before rows (r j) (v j) (v (j+1))
  hit : ∀ j < l, v (j+1) ∈ T (r j)
  same : ∀ j < l, block rows W (r j) (v j) = block rows W (r j) (v (j+1))
  apart : ∀ a b, a < b → b < l → r a = r b →
    block rows W (r a) (v a) ≠ block rows W (r a) (v b)
  diff : ∀ j < l, r j = R → block rows W R (v j) ≠ block rows W R (v 0)

structure Clean (rows : Fin p → List (Fin n)) (k : ℕ) : Prop where
  unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y
  safe : NoDirectedComparisonTriangle rows
  free : BridgeFree (Before rows) k
  low : 7 ≤ k
  high : k ≤ 12

namespace Trace
variable (w : Trace rows W k T) (h : Clean rows k)

theorem segment {a b : ℕ} (ab : a ≤ b) (bl : b ≤ w.l) :
    Route rows (w.v a) (w.v b) (List.ofFn fun j : Fin (b-a) => w.r (a+j.val)) := by
  have s := Route.segment w.v w.r a (b-a) (rows := rows) fun j _ e => w.step j (by omega)
  rwa [Nat.add_sub_of_le ab] at s

include h in
theorem down {a b : ℕ} {P : Fin p} (ab : a ≤ b) (bl : b ≤ w.l)
    (x : w.v a ∈ rows P) (y : w.v b ∈ rows P)
    (ne : block rows W P (w.v a) ≠ block rows W P (w.v b))
    (off : ∀ j, a ≤ j → j < b → w.r j ≠ P) :
    2 ≤ b-a ∧ (b-a ≤ 6 → 3 ≤ b-a ∧ block rows W P (w.v b) < block rows W P (w.v a)) := by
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
  have seven : BridgeFree (Before rows) 7 := fun _ le => h.free (le.trans h.low)
  rcases listBefore_total (paths := rows) x y different with xy|yx
  · exact (h.safe.noWalkSeven h.unique seven (by omega) xy).false walk |>.elim
  refine ⟨?_,lt_of_le_of_ne (Nat.div_le_div_right yx.2.2.le) ne.symm⟩
  by_contra! bad
  have e : b = a+2 := by omega
  subst b
  exact h.safe (w.step a (by omega)) (w.step (a+1) (by omega)) yx

end Trace
end OnlineReachabilityPreservers.Span
