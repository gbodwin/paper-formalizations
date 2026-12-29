import Directed.LiftScan
namespace Directed.Potential
open Poly Height Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ) (l : Tags (Fintype.card V)) (p : Plan V)

def send (e : ℕ) (h : Valid G U a b B p) : Emit.Wire (Fintype.card V) e :=
  complete G U a b B (Emit.index V) e (price p.1) (trial l (scan G U a b B l p h))

def Accepted {e : ℕ} (w : Emit.Wire (Fintype.card V) e) :=
  let t := Emit.parse (Emit.index V) w
  Emit.inspect G U a b (Emit.index V) B t = true ∧ readX t = price p.1

theorem send_spec (h : Valid G U a b B p) {k e : ℕ} (m : Small k (4*B))
    (r : radius (Fintype.card V+1) k ≤ e) (s : ∀ i, Small (e+1) (price p.1 i)) :
    Accepted G U a b B p (send G U a b B l p e h) :=
  complete_spec G U a b B _ _ h.project m r s (scan_spec G U a b B l h).2.1

def width := max (radius (Fintype.card V+1) (bits (4*B)))
  (univ.sup (fun i => bits (price p.1 i)))

omit [LinearOrder V] in
theorem width_small (i : V) : Small (width B p + 1) (price p.1 i) :=
  (input _).mono ((le_sup (f:=fun i => bits (price p.1 i)) (mem_univ i)).trans
    ((le_max_right ..).trans (Nat.le_add_right ..)))

theorem checked (h : check G U a b B p = true) : Valid G U a b B p := by
  rwa [check,decide_eq_true_eq] at h

def deliver : Option (Emit.Wire (Fintype.card V) (width B p)) :=
  if h : check G U a b B p = true then
    some (send G U a b B l p (width B p) (checked G U a b B p h))
  else none

theorem deliver_iff : (deliver G U a b B l p).isSome = true ↔ Valid G U a b B p := by
  unfold deliver
  split <;> simp_all [check,Valid]
  rename_i h
  exact checked G U a b B p h

theorem delivered {w} (e : deliver G U a b B l p = some w) : Accepted G U a b B p w := by
  unfold deliver at e
  split at e
  · cases e
    exact send_spec G U a b B l p _ (input _) (le_max_left ..) (width_small B p)
  contradiction

def Fits (L : ℚ) :=
  Small (coeffBits (Fintype.card V) L) (4*B) ∧
  ∀ i, Small (power (Fintype.card V) L + 1) (price p.1 i)

instance decFits (L : ℚ) : Decidable (Fits B p L) := by unfold Fits Small; infer_instance

def fixed (L : ℚ) : Option (Emit.Message V L) :=
  if h : check G U a b B p = true ∧ Fits B p L then
    some (send G U a b B l p (power (Fintype.card V) L) (checked G U a b B p h.1))
  else none

theorem fixed_iff (L : ℚ) : (fixed G U a b B l p L).isSome = true ↔
    Valid G U a b B p ∧ Fits B p L := by
  unfold fixed
  split <;> simp_all [check,Valid]
  rename_i h
  exact checked G U a b B p h.1

theorem fixed_spec {L : ℚ} {w} (e : fixed G U a b B l p L = some w) :
    Emit.audit G U a b B L w = true ∧ Emit.proposal U L w = restore U (price p.1) := by
  unfold fixed at e
  split at e
  next h =>
    cases e
    have q := send_spec G U a b B l p (checked G U a b B p h.1) h.2.1 (le_refl (power (Fintype.card V) L)) h.2.2
    refine ⟨q.1,?_⟩
    funext i
    simp only [Emit.proposal,q.2,restore]
  contradiction
end Directed.Potential
