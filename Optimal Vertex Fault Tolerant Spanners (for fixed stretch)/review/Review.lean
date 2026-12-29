import FixedStretch
import Lean.Util.CollectAxioms
open SimpleGraph VFTSpanners FixedStretch FixedStretch.Transfer
open scoped ENNReal
attribute [local instance] Classical.propDecidable
namespace Review

/- Compare directly with mathlib's ordinary graph distance, explicitly
   returning infinity for an unreachable pair. -/
theorem auditMetric {V : Type} [DecidableEq V] (G : SimpleGraph V) (x y : V) :
    faultDistance G unitW ∅ x y =
    if G.Reachable x y then (G.dist x y : ℝ≥0∞) else ⊤ := by
  unfold faultDistance
  split
  · rename_i hr
    apply le_antisymm
    · obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
      refine iInf_le_of_le ⟨p, by simp [Avoids]⟩ ?_
      simp [Consumer.unit_length,hp]
    · apply le_iInf
      intro w
      simp only [Consumer.unit_length, ENNReal.ofReal_natCast]
      exact_mod_cast G.dist_le w.val
  · rename_i hn
    apply top_unique
    apply le_iInf
    intro p
    exact (hn ⟨p.val⟩).elim

/- Reconstruct the exact-width consumer from the tariff proof alone.
   No use of Transfer.LocalBounds or of the final refutation. -/
theorem exactTail :
    ∃ H : ℕ, ∀ h ≥ H, ∃ N : ℕ, ∀ n ≥ N, ∃ b : ℕ,
      b^2 ≤ 107667467658621707034714502931043844096*h^2*n^3 ∧
      ∃ (write : SimpleGraph (Fin n) → List Bool)
        (read : List Bool → Fin n → Fin n → Finset (Sym2 (Fin n)) → ℝ≥0∞),
        (∀ G, (write G).length = b) ∧
        ∀ G x y (F : Finset (Sym2 (Fin n))),
          (↑F : Set _) ⊆ G.edgeSet → F.card ≤ h^4 →
          let L := G.deleteEdges F
          let d := if L.Reachable x y then (L.dist x y : ℝ≥0∞) else ⊤
          d ≤ read (write G) x y F ∧ read (write G) x y F ≤ 3*d := by
  obtain ⟨H,ht⟩ := tariff
  refine ⟨H+1, ?_⟩
  intro h hh
  obtain ⟨N,hs⟩ := ht h (by omega)
  refine ⟨N+1, ?_⟩
  intro n hn
  have hsize : N ≤ Fintype.card (Fin n) := by simp; omega
  have hlocal := billing factor h (by omega) (hs (Fin n) hsize)
  obtain ⟨write,read,hlen,hok⟩ := all_graphs (h^4) _ hlocal
  refine ⟨bill factor h n (n^2), ?_, write, fun w x y F => read w x y ⟨∅,F⟩, ?_, ?_⟩
  · have hb := Nat.pow_le_pow_left (bill_bound factor h n (n^2)) 2
    rw [mul_pow,mul_pow] at hb
    apply hb.trans
    have he : 4*(multiplier factor)^2 = 107667467658621707034714502931043844096 := by decide
    rw [← he]
    apply (Nat.mul_le_mul_left _ (grid_size (by omega : 0 < n)).2).trans
    exact le_of_eq (by ring)
  · intro G
    simpa using hlen G
  · intro G x y F hF hsize'
    have hh' := hok G le_top x y ⟨∅,F⟩ ⟨rfl,hsize',fun _ h => hF h⟩
    simpa only [FixedStretch.dist,auditMetric,Nat.cast_ofNat] using hh'

theorem coexist :
    ∀ C : ℕ, 0 < C → ∃ h ≥ 1, ∃ b : ℕ → ℕ, Fits .edge 3 (h^4) b ∧
      (∃ N, ∀ n ≥ N, C*(b n)^2 < h^4*n^3) ∧
      (∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, ∃ n ≥ M, h^4*n^3 ≤ D*(b n)^2) := by
  intro C _
  obtain ⟨K,H,t⟩ := unweighted_oracle
  let h := H+C*K+1
  have hh : 0 < h := by unfold h; omega
  have hsq : C*K < h^2 := lt_of_lt_of_le (by unfold h;omega : C*K < h)
    (Nat.le_self_pow (by decide) h)
  obtain ⟨N,b,hfit,hup⟩ := t h (by unfold h;omega)
  refine ⟨h,hh,b,hfit,⟨N+1,?_⟩,?_⟩
  · intro n hn
    have hn' : 0 < n := by omega
    calc
      _ ≤ C*(K*h^2*n^3) := Nat.mul_le_mul_left C (hup n (by omega))
      _ = C*K*(h^2*n^3) := by ring
      _ < h^2*(h^2*n^3) := Nat.mul_lt_mul_of_pos_right hsq (by positivity)
      _ = h^4*n^3 := by ring
  · have low : ¬ ∃ bits, Fits .edge 3 (h^4) bits ∧
        (∀ D : ℕ, 0 < D → ∃ N : ℕ, ∀ n ≥ N, D*bits n^2 < h^4*n^3) := by
      simpa only [scale,ite_true,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,mul_one,
        pow_one,PowerLittleO] using theorem5 2 (h^4) (by decide) (Nat.pow_pos hh) girth_two
    by_contra! he
    exact low ⟨b,hfit,he⟩
#print axioms Review.exactTail
#print axioms Review.coexist
end Review

/- Traverse kernel declaration bodies directly. This is separate from
   Lean.collectAxioms and deliberately bypasses its cached extension. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).checked.get
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[``Review.exactTail, ``Review.coexist, ``Transfer.unweighted_oracle,
      ``Transfer.localBounds, ``Transfer.not_uniform] do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    let mut axs : NameSet := {}
    for _ in [:3000000] do
      if todo.isEmpty then break
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some info := env.find? c | throwError "No kernel declaration for {c}"
      todo := todo ++ info.type.getUsedConstants
      match info with
      | .axiomInfo _ => axs := axs.insert c
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .thmInfo d => todo := todo ++ d.value.getUsedConstants
      | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | _ => pure ()
    unless todo.isEmpty do throwError "Traversal exceeded its safety limit"
    unless axs.toArray.all (fun c => allowed.contains c) do throwError "Unexpected axioms {axs.toArray}"
    let propSeen := seen.contains ``Transfer.LocalBounds
    let proofSeen := seen.contains ``Transfer.localBounds
    let requireLocal := root == ``Transfer.localBounds || root == ``Transfer.not_uniform
    unless propSeen == requireLocal && proofSeen == requireLocal do
      throwError "Unexpected dependency on the local condition in {root}"
    unless seen.contains ``Transfer.tariff do throwError "Missing tariff proof in {root}"
    logInfo m!"{root} reaches {seen.toArray.size} constants, LocalBounds={propSeen}, localBounds={proofSeen}, tariff=true, axioms={axs.toArray}"
