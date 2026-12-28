import RestorableShortestPaths.PrivateDelays
import Mathlib.Algebra.Field.ZMod

/-! # Simultaneous load bound with one polynomial per center

Every center's seed consists of k field elements. All job IDs are publicly
distinct field points. A port event depends only on that job's evaluations
at its supporting centers. Events at k distinct jobs factor exactly, even
when the jobs use overlapping center sets.
-/

namespace RestorableShortestPaths.Schedule.Private

variable {C N k m h d Q p : Nat} [Fact N.Prime]

abbrev Tape (C k N : Nat) := Fin C → Fin k → ZMod N

def words (a : Tape C k N) (id : Fin m → Fin N) (i : Fin m) (u : Fin C) : Fin N :=
  (ZMod.finEquiv N).symm (Seed.draw (a u) (ZMod.finEquiv N (id i)))

noncomputable def rearrange (id : Fin k → Fin N) (hi : Function.Injective id) :
    Tape C k N ≃ (Fin k → Fin C → Fin N) :=
  (Seed.jointEquiv (C := Fin C) (fun i => ZMod.finEquiv N (id i))
    ((ZMod.finEquiv N).injective.comp hi)).trans
    (Equiv.piCongrRight fun _ : Fin k => Equiv.piCongrRight fun _ : Fin C => (ZMod.finEquiv N).symm.toEquiv)

@[simp] theorem rearrange_values (id : Fin k → Fin N) (hi : Function.Injective id)
    (a : Tape C k N) (j : Fin k) (u : Fin C) :
    rearrange id hi a j u = words a id j u := rfl

def event (id : Fin m → Fin N) (B : Fin m → Finset (Fin C → Fin N)) (i : Fin m) :
    Finset (Tape C k N) := Finset.univ.filter (fun a => words a id i ∈ B i)

theorem factor (id : Fin m → Fin N) (hid : Function.Injective id)
    (B : Fin m → Finset (Fin C → Fin N)) (i : Fin k → Fin m) (hi : Function.Injective i) :
    (Moment.allMarked (event (k := k) id B) i).card = ∏ j, (B (i j)).card := by
  classical
  let E := rearrange (C := C) (id ∘ i) (hid.comp hi)
  have he : Moment.allMarked (event (k := k) id B) i =
      (Fintype.piFinset (fun j => B (i j))).map E.symm.toEmbedding := by
    ext a
    constructor
    · intro ha
      have ht := (Finset.mem_filter.mp ha).2.2
      apply Finset.mem_map.mpr
      exact ⟨E a,Fintype.mem_piFinset.mpr (fun j => (Finset.mem_filter.mp (ht j)).2),E.symm_apply_apply a⟩
    · intro ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,hi,fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      change E (E.symm y) j ∈ B (i j)
      rw [E.apply_symm_apply]
      exact Fintype.mem_piFinset.mp hy j
  rw [he,Finset.card_map,Fintype.card_piFinset]

theorem load (id : Fin m → Fin N) (hid : Function.Injective id)
    (B : Fin m → Finset (Fin C → Fin N)) (w : Fin m → Nat)
    (hw : ∑ i, w i ≤ k*Q) (hk : 0 < k) (hQ : 0 < Q)
    (he : ∀ i, (B i).card*Q ≤ N^C*w i) :
    (Finset.univ.filter (fun a : Tape C k N => 3*k ≤ (Moment.marks (event id B) a).card)).card *
      2^k ≤ Fintype.card (Tape C k N) := by
  apply Moment.tail _ w hk hQ hw
  intro i hi
  rw [factor id hid B i hi]
  have hh := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin k))) (fun j _ => he (i j))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  have hc : Fintype.card (Tape C k N) = (N^C)^k := by simp [Tape,ZMod.card,← Nat.pow_mul,Nat.mul_comm]
  simpa only [hc] using hh

variable [NeZero h]

def portBad (id : Fin m → Fin N) (Q phase : Nat) (s : Fin m → Finset (Fin d))
    (valid : Fin m → Fin d → Finset (Fin C)) : Finset (Tape C k N) :=
  Finset.univ.filter (fun a => 3*k ≤ (Moment.marks
    (event id (fun i => due (h := h) Q phase (s i) (valid i))) a).card)

theorem port_tail (id : Fin m → Fin N) (hid : Function.Injective id)
    (phase : Nat) (s : Fin m → Finset (Fin d)) (valid : Fin m → Fin d → Finset (Fin C))
    (hc : 16*(∑ i, (s i).card) ≤ k*Q) (hk : 0 < k) (hQ : 0 < Q)
    (hN : Q*h ≤ N) (hv : ∀ i r, r ∈ s i → h ≤ (valid i r).card ∧ (valid i r).card ≤ 8*h) :
    (portBad (h := h) (k := k) id Q phase s valid).card*2^k ≤ Fintype.card (Tape C k N) := by
  apply load id hid _ (fun i => 16*(s i).card) (by simpa only [Finset.mul_sum] using hc) hk hQ
  intro i
  rw [Nat.mul_comm (N^C)]
  exact due_count phase (s i) (valid i) (hv i) hN

end RestorableShortestPaths.Schedule.Private
