import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

/-! # A short private seed per cluster

The local program evaluates its k field coefficients at a public job ID.
For any k distinct jobs, evaluation is a bijection. This remains true
simultaneously at every independently seeded cluster and layer. All jobs
in a chosen tuple thus receive independent whole arrays of cluster words.
-/

namespace RestorableShortestPaths.Schedule.Seed
open Polynomial

variable {F : Type*} [Field F] [Fintype F] {k : Nat}

def draw (s : Fin k → F) (x : F) : F := ∑ i, s i*x^i.val

theorem evaluate_bijective (id : Fin k → F) (hi : Function.Injective id) :
    Function.Bijective (fun (s : Fin k → F) (i : Fin k) => draw s (id i)) := by
  classical
  suffices hs : Function.Surjective (fun (s : Fin k → F) (i : Fin k) => draw s (id i)) from
    ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  intro target
  let p := Lagrange.interpolate Finset.univ id target
  have hp : p ∈ degreeLT F k := mem_degreeLT.mpr (by
    simpa only [Finset.card_univ,Fintype.card_fin,p] using Lagrange.degree_interpolate_lt target (s := Finset.univ) hi.injOn)
  refine ⟨degreeLTEquiv F k ⟨p,hp⟩,?_⟩
  funext i
  exact (eval_eq_sum_degreeLTEquiv hp (id i)).symm.trans
    (Lagrange.eval_interpolate_at_node _ hi.injOn (Finset.mem_univ i))

variable {C : Type*}

/-- Re-index the entire joint seed space, leaving the distribution unchanged. -/
noncomputable def jointEquiv (id : Fin k → F) (hi : Function.Injective id) :
    (C → Fin k → F) ≃ (Fin k → C → F) :=
  let e := Equiv.ofBijective _ (evaluate_bijective id hi)
  (Equiv.piCongrRight fun _ : C => e).trans (Equiv.piComm ..)

@[simp] theorem joint_apply (id : Fin k → F) (hi : Function.Injective id)
    (s : C → Fin k → F) (i : Fin k) (c : C) :
    jointEquiv id hi s i c = draw (s c) (id i) := rfl

theorem joint_count [Fintype C] [DecidableEq C] (id : Fin k → F) (hi : Function.Injective id)
    (B : Fin k → Finset (C → F)) :
    let E := jointEquiv (C := C) id hi
    ∀ [DecidablePred (fun s => ∀ i, E s i ∈ B i)],
    (Finset.univ.filter (fun s => ∀ i, E s i ∈ B i)).card = ∏ i, (B i).card := by
  classical
  intro E dec
  have he : (Finset.univ.filter (fun s => ∀ i, E s i ∈ B i)) =
      (Fintype.piFinset B).map E.symm.toEmbedding := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,
      Equiv.toEmbedding_apply,Fintype.mem_piFinset]
    constructor
    · exact fun h => ⟨E s,h,E.symm_apply_apply s⟩
    · rintro ⟨y,hy,rfl⟩
      rwa [E.apply_symm_apply]
  rw [he,Finset.card_map,Fintype.card_piFinset]

/-- The uniform field alphabet can include all job identifiers and all the
raw words needed for the delay buckets with only one extra binary digit. -/
theorem choose_prime (K : Nat) (hK : K ≠ 0) : ∃ p, Nat.Prime p ∧ K < p ∧ p ≤ 2*K :=
  Nat.exists_prime_lt_and_le_two_mul K hK

end RestorableShortestPaths.Schedule.Seed
