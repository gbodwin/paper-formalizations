import OnlineReachabilityPreservers.WindowStripAttach
import Mathlib.Data.Fintype.EquivFin

/-! Order the low terminal paths first, then high terminal paths,
then supports and finally the long main paths. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
open Layout
variable {N t d : ℕ} [NeZero d] [Nontrivial (ZMod d)]

instance fiberFinite {n : ℕ} (b : Band n) : Finite (b.Fiber d) := by
  unfold Band.Fiber
  infer_instance

namespace Pattern
variable (p : Pattern N t)

def priority : p.Index d → ℕ
  | .inl (.inl _) => 3
  | .inl (.inr _) => 2
  | .inr e => if e.2.1 then 1 else 0

def name (i : p.Index d) : Lex (ℕ × ℕ) :=
  toLex (p.priority i,(Finite.equivFin (p.Index d) i).val)

instance arrival : LinearOrder (p.Index d) :=
  LinearOrder.lift' p.name fun _ _ eq => (Finite.equivFin _).injective
    (Fin.ext (congrArg (fun k => (ofLex k).2) eq))

variable {p} {i j : p.Index d}

theorem earlier (h : p.priority i < p.priority j) : i < j :=
  (show p.name i < p.name j from Prod.Lex.lt_iff.mpr (.inl h))

theorem ordered (h : i < j) : p.priority i ≤ p.priority j := by
  rcases Prod.Lex.lt_iff.mp (show p.name i < p.name j from h) with lt|⟨eq,_⟩
  · exact le_of_lt lt
  exact le_of_eq eq

theorem allowed (p : Pattern N t) (d : ℕ) [NeZero d] [Nontrivial (ZMod d)] :
    HalfBridgeFree (@Link N t d _ _ p) 6 := by
  intro k small b h
  obtain ⟨e,f,r,a,bad⟩ := precedence b small
  rw [r,a] at h
  have le := ordered h
  change (if f.2.1 then 1 else 0 : ℕ) ≤ (if e.2.1 then 1 else 0 : ℕ) at le
  apply bad
  cases hf : f.2.1 <;> cases he : e.2.1 <;> simp [hf,he] at le <;> decide

end Pattern
end OnlineReachabilityPreservers.WindowStrip
