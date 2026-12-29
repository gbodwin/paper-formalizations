prelude
import Loss36
/-! Direct law transfer adapted from Draw35/Sample35.lean.
The input now consists only of directed layers and a global additive guarantee. -/
namespace Flow36
open JointCover Host Fabric Tickets Rounding Sample Appendix
variable {A V E : Type} [DecidableEq V] [DecidableEq A] [DecidableEq E]
  {ends : A → V × V} {phys : E → V × V} {xs : List A} {D R : A → Nat}
  {G : List E} {L c B j : Nat} {F : A → Table V E}
  (h : Data ends phys xs D G L c B R F) (gap : Gap xs D R B)
include h gap

local notation "P₀" => menu ends R F
theorem actualMean {e : E} (he : e ∈ G) :
    100 * mass (samples xs D P₀) (Appendix.load xs D e) ≤ (100*c+1) * (samples xs D P₀).length := by
  let U := samples xs D P₀
  let S := seeds xs P₀
  have marg : ∀ z ∈ jobs xs D, mass U (fun f => useAt e (f z)) * S.length =
      supplyAt xs P₀ e z.1 * U.length := by
    intro z hz
    have ha := (tagged.mp hz).1
    apply Nat.eq_of_mul_eq_mul_left (filled h gap _ ha)
    have a1 : mass U (fun f => useAt e (f z)) * (P₀ z.1).length =
        mass (P₀ z.1) (useAt e) * U.length :=
      marginal [] (fun y : A × Nat => P₀ y.1) hz (useAt e)
    have a2 : supplyAt xs P₀ e z.1 * (P₀ z.1).length =
        mass (P₀ z.1) (useAt e) * S.length :=
      marginal [] P₀ ha (useAt e)
    rw [← Nat.mul_assoc,← Nat.mul_assoc (P₀ z.1).length (supplyAt xs P₀ e z.1),
      Nat.mul_comm (P₀ z.1).length, a1,Nat.mul_comm (P₀ z.1).length,a2]
    ac_rfl
  have eq : mass U (Appendix.load xs D e) * S.length = Appendix.bill xs P₀ D e * U.length := by
    unfold Appendix.load
    simp only [mjoin]
    rw [swapMass U (jobs xs D) (fun f z => mass (f z) (hit e)),← mscale]
    exact (list_congr marg).trans (mscale _ _ _)
  have expected : 100 * Appendix.bill xs P₀ D e ≤ (100*c+1)*S.length := by
    rw [account]
    exact estimate h gap S e he (fun a i => useAt e (i a))
      (fun _ ha => marginal [] P₀ ha (useAt e)) (fun _ ha _ hi =>
      oneHit (Flow36.legal (h.flow _ ha) (h.height _ ha) (Tickets.legal hi _ ha)).2 e)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.length from pos [] (filled h gap))
  change 100 * mass U _ * S.length ≤ (100*c+1)*U.length*S.length
  rw [Nat.mul_assoc 100,eq,← Nat.mul_assoc 100]
  exact Nat.le_trans (Nat.mul_le_mul_right U.length expected) (Nat.le_of_eq (by unfold S; ac_rfl))

/-- The direct law is nonempty, every sample routes every requested unit within the
hop bound, and the congestion failure probability is at most |G|/2^j. -/
theorem rounding (hc : 0 < c) (hj : 400*j ≤ c) :
    let U := samples xs D P₀
    0 < U.length ∧
    (∀ f ∈ U, ∀ z ∈ jobs xs D, Connects phys G L (ends z.1) (f z)) ∧
    (∀ e ∈ G, 100 * mass U (Appendix.load xs D e) ≤ (100*c+1) * U.length) ∧
    Sample.count U (fun f => ¬ Embeds (fun z => ends z.1) phys (jobs xs D) G L (11*c/10) f) *
      2^j ≤ G.length * U.length := by
  let U := samples xs D P₀
  let S := seeds xs P₀
  let d := fun _ : A => ([] : List E)
  let X := draw d S (jobs xs D)
  let bad := fun f => ¬ Embeds (fun z => ends z.1) phys (jobs xs D) G L (11*c/10) f
  have key : ∀ z ∈ jobs xs D, z.1 ∈ xs := fun _ hz => (tagged.mp hz).1
  refine ⟨pos [] (fun z hz => filled h gap _ (key z hz)),?_,fun _ he => actualMean h gap he,?_⟩
  · exact fun _ hf z hz => (Flow36.legal (h.flow _ (key z hz)) (h.height _ (key z hz)) (Tickets.legal hf z hz)).1
  · have posX : 0 < X.length := by
      unfold X
      rw [length_draw]
      exact Nat.pow_pos (pos [] (filled h gap))
    have eq : Sample.count X (fun f => bad (Tickets.read Prod.fst f)) * U.length =
        Sample.count U bad * X.length :=
      transfer Prod.fst [] P₀ key (fun f => Sample.bit (bad f))
    have tail : Sample.count X (fun f => bad (Tickets.read Prod.fst f)) * 2^j ≤ G.length * X.length :=
      lemma_3_3 (d := d) (fun _ he => he) (unique h.labels) hc hj (fraction h gap hc)
    apply Nat.le_of_mul_le_mul_right _ posX
    change Sample.count U bad * 2^j * X.length ≤ G.length * U.length * X.length
    rw [Nat.mul_assoc,Nat.mul_comm (2^j),← Nat.mul_assoc,← eq,Nat.mul_assoc,
      Nat.mul_comm U.length,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right U.length tail) (Nat.le_of_eq (by ac_rfl))

end Flow36
