import LightEFTSpanners.CorrectedFairBatch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! A rectangular fair tape, indexed by candidate position first. The
tail is installed before the head, just as in executionLaw. All states
in an adaptive run therefore see the original assignment distribution
on success, and the error bound below also charges rejected tapes. -/
namespace LightEFTSpanners.Fair
open Finset FiniteProbability CorrectedVoting

abbrev Samples (V J : Type*) (m : ℕ) := J → Fin m → Finset (Sym2 V)

variable {V J : Type*} [DecidableEq V] {m : ℕ}

def install : (l : List (Sym2 V)) → (Fin l.length → Samples V J m) → Assignment V J m :=
  List.rec (motive := fun l => (Fin l.length → Samples V J m) → Assignment V J m)
    (fun _ _ _ _ => ∅)
    (fun e _ prev x => Function.update (prev (fun i => x i.succ)) e (x 0))

theorem install_cons (e : Sym2 V) (es : List (Sym2 V))
    (x : Fin (es.length+1) → Samples V J m) :
    install (e :: es) x =
      Function.update (install es (fun i => x i.succ)) e (x 0) := rfl

variable [Fintype V] [Fintype J] [DecidableEq J]
attribute [local instance] Classical.propDecidable

private theorem map_bind {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : Law X) (g : X → Y) (k : Y → Law Z) :
    (p.map g).bind k = p.bind (fun x => k (g x)) := by
  unfold Law.map Law.bind
  congr 1
  funext z
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [Law.pure]

private theorem law_mass_ext {X : Type*} [Fintype X] {p q : Law X}
    (h : ∀ x, p.mass x = q.mass x) : p = q := by
  cases p
  cases q
  congr 1
  exact funext h

theorem install_law (f : ℕ) (hf : 2 ≤ f) (l : List (Sym2 V)) :
    (productLaw (J:=Fin l.length) (freshBatchLaw (V:=V) (J:=J) f hf m)).map (install l) =
      executionLaw f hf m l := by
  induction l with
  | nil =>
    apply law_mass_ext
    intro y
    simp [Law.map,Law.bind,productLaw,executionLaw,install]
  | cons e es ih =>
    rw [executionLaw,← ih,map_bind]
    apply law_mass_ext
    intro y
    let q := freshBatchLaw (V:=V) (J:=J) f hf m
    let lift := Fin.consEquiv (n:=es.length) (fun _ => Samples V J m)
    change (∑ x : Fin (es.length+1) → Samples V J m,
      (∏ i, q.mass (x i)) * (Law.pure (install (e :: es) x)).mass y) =
        ∑ a : Fin es.length → Samples V J m, (∏ i, q.mass (a i)) *
          ∑ b, q.mass b * (Law.pure (Function.update (install es a) e b)).mass y
    rw [← Equiv.sum_comp lift,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [Fin.prod_univ_succ,install_cons]
    simp only [lift,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
    ring

abbrev TapeWords (V J : Type*) (m b d : ℕ) := Fin d → Block V J m b

def decode (J : Type*) [Fintype J] [DecidableEq J] (f m b : ℕ) (l : List (Sym2 V)) :
    Decoder (TapeWords V J m b l.length) (Assignment V J m) :=
  ((fresh V J f m b).batch (Fin l.length)).map (install l)

noncomputable def tapeLaw (V J : Type*) [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    (m b d : ℕ) : Law (TapeWords V J m b d) := productLaw (blockLaw V J m b)

def cells (V J : Type*) [Fintype V] [DecidableEq V] [Fintype J] (m d : ℕ) : ℕ :=
  Fintype.card (Sym2 V) * m * Fintype.card J * d

theorem tape_spec (f m b : ℕ) (hf : 2 ≤ f) (l : List (Sym2 V)) :
    Simulates (decode J f m b l) (tapeLaw V J m b l.length) (executionLaw f hf m l)
      (rate f b ^ cells V J m l.length) := by
  rw [← install_law,cells,pow_mul]
  have h := (fresh_spec (V:=V) (J:=J) f m b hf).batch (J:=Fin l.length)
  rw [Fintype.card_fin] at h
  exact h.map (install l)

end LightEFTSpanners.Fair
