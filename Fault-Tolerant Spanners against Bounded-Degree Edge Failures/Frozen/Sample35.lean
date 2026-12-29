prelude
import Normalize35
namespace Appendix
open JointCover Host Fabric Tickets Rounding Sample
variable {A V E : Type} [DecidableEq A] [DecidableEq E]
  {ends : A → V × V} {phys : E → V × V} {xs : List A} {D : A → Nat}
  {G : List E} {L c M B j : Nat} {p : A → List (List E)}

/-- Direct product, one independent ticket for each tagged demand unit. -/
def samples (xs : List A) (D : A → Nat) (p : A → List (List E)) :=
  law [] (fun z : A × Nat => p z.1) (jobs xs D)

def load (xs : List A) (D : A → Nat) (e : E) (f : A × Nat → List E) :=
  mass ((jobs xs D).flatMap f) (hit e)

variable (h : Supply ends phys xs D G L c M B p)
include h

theorem actualMean {e : E} (he : e ∈ G) :
    100 * mass (samples xs D p) (load xs D e) ≤ (100*c+1) * (samples xs D p).length := by
  let U := samples xs D p
  let S := seeds xs p
  have marg : ∀ z ∈ jobs xs D, mass U (fun f => useAt e (f z)) * S.length =
      supplyAt xs p e z.1 * U.length := by
    intro z hz
    have ha := (tagged.mp hz).1
    apply Nat.eq_of_mul_eq_mul_left (live h _ ha)
    have a1 : mass U (fun f => useAt e (f z)) * (p z.1).length =
        mass (p z.1) (useAt e) * U.length :=
      marginal [] (fun y : A × Nat => p y.1) hz (useAt e)
    have a2 : supplyAt xs p e z.1 * (p z.1).length =
        mass (p z.1) (useAt e) * S.length :=
      marginal [] p ha (useAt e)
    rw [← Nat.mul_assoc,← Nat.mul_assoc (p z.1).length (supplyAt xs p e z.1),
      Nat.mul_comm (p z.1).length, a1,Nat.mul_comm (p z.1).length,a2]
    ac_rfl
  have eq : mass U (load xs D e) * S.length = bill xs p D e * U.length := by
    unfold load
    simp only [mjoin]
    rw [swapMass U (jobs xs D) (fun f z => mass (f z) (hit e)),← mscale]
    exact (list_congr marg).trans (mscale _ _ _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.length from pos [] (live h))
  change 100 * mass U _ * S.length ≤ (100*c+1)*U.length*S.length
  rw [Nat.mul_assoc 100,eq,← Nat.mul_assoc 100]
  exact Nat.le_trans (Nat.mul_le_mul_right U.length (expected h he)) (Nat.le_of_eq (by unfold S; ac_rfl))

/-- The direct law is nonempty, every sample routes every requested unit within the
hop bound, and the congestion failure probability is at most |G|/2^j. -/
theorem rounding (hc : 0 < c) (hj : 400*j ≤ c) :
    let U := samples xs D p
    0 < U.length ∧
    (∀ f ∈ U, ∀ z ∈ jobs xs D, Connects phys G L (ends z.1) (f z)) ∧
    (∀ e ∈ G, 100 * mass U (load xs D e) ≤ (100*c+1) * U.length) ∧
    count U (fun f => ¬ Embeds (fun z => ends z.1) phys (jobs xs D) G L (11*c/10) f) *
      2^j ≤ G.length * U.length := by
  let U := samples xs D p
  let S := seeds xs p
  let d := fun _ : A => ([] : List E)
  let X := draw d S (jobs xs D)
  let bad := fun f => ¬ Embeds (fun z => ends z.1) phys (jobs xs D) G L (11*c/10) f
  have key : ∀ z ∈ jobs xs D, z.1 ∈ xs := fun _ hz => (tagged.mp hz).1
  refine ⟨pos [] (fun z hz => live h _ (key z hz)),?_,fun _ he => actualMean h he,?_⟩
  · exact fun _ hf z hz => h.short _ (key z hz) _ (legal hf z hz)
  · have posX : 0 < X.length := by
      unfold X
      rw [length_draw]
      exact Nat.pow_pos (pos [] (live h))
    have eq : count X (fun f => bad (Tickets.read Prod.fst f)) * U.length =
        count U bad * X.length :=
      transfer Prod.fst [] p key (fun f => Sample.bit (bad f))
    have tail : count X (fun f => bad (Tickets.read Prod.fst f)) * 2^j ≤ G.length * X.length :=
      lemma_3_3 (d := d) (fun _ he => he) (unique h.labels) hc hj (standard h hc)
    apply Nat.le_of_mul_le_mul_right _ posX
    change count U bad * 2^j * X.length ≤ G.length * U.length * X.length
    rw [Nat.mul_assoc,Nat.mul_comm (2^j),← Nat.mul_assoc,← eq,Nat.mul_assoc,
      Nat.mul_comm U.length,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right U.length tail) (Nat.le_of_eq (by ac_rfl))

end Appendix
