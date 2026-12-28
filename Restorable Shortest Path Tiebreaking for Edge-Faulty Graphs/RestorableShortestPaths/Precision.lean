import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! A precision diagnostic for the quantifiers in distributed Lemma 34.
A finite deterministic two-party transcript cannot compare unrestricted
precision inputs even when distinctness is promised. -/
namespace RestorableShortestPaths.Precision

/-- Across a network cut either side can perform arbitrary local computation.
The leaf output is allowed to depend on the receiving party's own input. -/
inductive Protocol where
  | answer (output : ℕ → Bool)
  | left (send : ℕ → Bool) (zero one : Protocol)
  | right (send : ℕ → Bool) (zero one : Protocol)

def Protocol.leaves : Protocol → ℕ
  | .answer _ => 1
  | .left _ l r | .right _ l r => l.leaves + r.leaves

def Protocol.run : Protocol → ℕ → ℕ → Bool
  | .answer out, _, y => out y
  | .left g l r, x,y => if g x then r.run x y else l.run x y
  | .right g l r,x,y => if g y then r.run x y else l.run x y

def Protocol.trace : (p : Protocol) → ℕ → ℕ → Fin p.leaves
  | .answer _,_,_ => ⟨0, by simp [leaves]⟩
  | .left g l r,x,y =>
      if g x then ⟨l.leaves+(r.trace x y).val, Nat.add_lt_add_left (r.trace x y).isLt _⟩
      else ⟨(l.trace x y).val, Nat.lt_of_lt_of_le (l.trace x y).isLt (Nat.le_add_right ..)⟩
  | .right g l r,x,y =>
      if g y then ⟨l.leaves+(r.trace x y).val, Nat.add_lt_add_left (r.trace x y).isLt _⟩
      else ⟨(l.trace x y).val, Nat.lt_of_lt_of_le (l.trace x y).isLt (Nat.le_add_right ..)⟩

/-- Equal terminal transcripts can be crossed; Bob gets the same result for
his original y even after Alice's x has been replaced. -/
private theorem rectangle (p : Protocol) (x y u v : ℕ)
    (h : p.trace x y = p.trace u v) : p.run u y = p.run x y := by
  induction p with
  | answer => rfl
  | left g l r il ir =>
    have hv := congrArg Fin.val h
    cases ex : g x <;> cases eu : g u <;> simp [Protocol.trace,Protocol.run,ex,eu] at hv ⊢
    · exact il (Fin.ext hv)
    · have := (l.trace x y).isLt; omega
    · have := (l.trace u v).isLt; omega
    · exact ir (Fin.ext hv)
  | right g l r il ir =>
    have hv := congrArg Fin.val h
    cases ey : g y <;> cases ev : g v <;> simp [Protocol.trace,Protocol.run,ey,ev] at hv ⊢
    · exact il (Fin.ext hv)
    · have := (l.trace x y).isLt; omega
    · have := (l.trace u v).isLt; omega
    · exact ir (Fin.ext hv)

theorem no_finite_exact_comparison (p : Protocol) :
    ¬ ∀ x y : ℕ, x ≠ y → p.run x y = decide (x < y) := by
  intro correct
  let code (i : Fin (p.leaves+1)) := p.trace (2*i.val) (2*i.val+1)
  have inj : Function.Injective code := by
    intro i j heq
    apply Fin.ext
    have impossible (i j : Fin (p.leaves+1)) (hij : i.val < j.val) (ht : code i = code j) : False := by
      have h := rectangle p (2*i.val) (2*i.val+1) (2*j.val) (2*j.val+1) ht
      rw [correct _ _ (by omega), correct _ _ (by omega)] at h
      simp [show ¬2*j.val < 2*i.val+1 by omega] at h
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (impossible _ _ h heq).elim
    · exact h
    · exact (impossible _ _ h heq.symm).elim
  have := Fintype.card_le_of_injective code inj
  simp at this

/-- The two candidate three-hop paths on a six-cycle can encode an arbitrarily
fine comparison. Each differing input changes a single local edge weight. -/
def perturb (k : ℕ) : ℚ := (1 - 1/((k : ℚ)+1))/16

theorem perturb_strict : StrictMono perturb := by
  intro i j hij
  have hi : (0 : ℚ) < i+1 := by positivity
  have hj : (i : ℚ)+1 < j+1 := by exact_mod_cast Nat.add_lt_add_right hij 1
  have h := one_div_lt_one_div_of_lt hi hj
  unfold perturb
  linarith

theorem branch_cost_iff (x y : ℕ) :
    1 + (1+perturb x) + 1 < 1 + (1+perturb y) + 1 ↔ x < y := by
  simpa only [add_lt_add_iff_right,add_lt_add_iff_left] using perturb_strict.lt_iff_lt

end RestorableShortestPaths.Precision
