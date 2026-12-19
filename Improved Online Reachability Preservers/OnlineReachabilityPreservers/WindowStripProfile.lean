import OnlineReachabilityPreservers.WindowStripScores
import OnlineReachabilityPreservers.WindowStripInvariant

/-! The prescribed score profile is invariant under numbering. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type} [LinearOrder I] [DecidableEq V] {b n : ℕ} {rows : I → List V}

def Realizes (rows : I → List V) (i : I) (m D K : ℕ) : Prop :=
  ∀ z ∈ rows i, m ≤ (rows i).idxOf z →
    rowStartRank rows i (RowArcStart rows i z) =
      ((rows i).idxOf z/D - 4^((rows i).idxOf z%(K*K)+1))*D ∧
    rowStartRank rows i (RowEarlyStart rows i z) = (rows i).idxOf z-1

variable {m D K : ℕ}

theorem Numbering.profile (e : Numbering rows b n) (nd : ∀ i, (rows i).Nodup)
    {i : Fin b} (h : Realizes rows (e.label i) m D K) : Realizes e.paths i m D K := by
  intro z hz lo
  rw [e.score nd (fun _ => e.arc nd),e.score nd (fun _ => e.early nd),← e.rank nd hz]
  exact h _ (e.on.mpr hz) (lo.trans_eq (e.rank nd hz).symm)

namespace Pattern
open Layout
variable {N t d : ℕ} [NeZero d] [Nontrivial (ZMod d)] (p : Pattern N t)

theorem realizes (pos : 0 < m) (len : m+t = N+1)
    (endpoints : ∀ j, (p.place j true).val = m+j.val)
    (cost : ∀ j, (p.place j false).val = ((m+j.val)/D - 4^((m+j.val)%(K*K)+1))*D)
    (g : Copy N d) : Realizes p.family (p.main g) m D K := by
  have inj : Function.Injective (fun j => p.place j true) := by
    intro j k eq
    exact Fin.ext (Nat.add_left_cancel ((endpoints j).symm.trans
      ((congrArg Fin.val eq).trans (endpoints k))))
  intro z hz lo
  obtain ⟨i,rfl⟩ := p.in_main hz
  rw [p.item_rank] at lo ⊢
  refine ⟨?_,p.early_score g i (pos.trans_le lo)⟩
  let j : Fin t := ⟨i.val-m,by omega⟩
  have eq : i = p.place j true := Fin.ext ((Nat.add_sub_of_le lo).symm.trans (endpoints j).symm)
  rw [eq,p.arc_score inj,cost,endpoints]

end Pattern
end OnlineReachabilityPreservers.WindowStrip
