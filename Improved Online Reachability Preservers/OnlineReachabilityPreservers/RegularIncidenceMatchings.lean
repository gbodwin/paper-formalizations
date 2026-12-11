import Mathlib.Combinatorics.Hall.Finite
import OnlineReachabilityPreservers.Restricted

/-! Factor regular bipartite incidence sets into perfect matchings. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

/-- A positive-degree regular bipartite incidence family has a perfect matching. -/
theorem exists_perfect_matching_of_regular_incidences {I V : Type*} [Fintype I] [Fintype V]
    [DecidableEq V] (adj : I → Finset V) {d : ℕ} (positive : 0 < d)
    (row : ∀ i, (adj i).card = d) (column : ∀ v, (occurrences adj v).card = d) :
    ∃ matching : I ≃ V, ∀ i, matching i ∈ adj i := by
  classical
  have hall (owners : Finset I) : owners.card ≤ (owners.biUnion adj).card := by
    let restricted (i : I) := if i ∈ owners then adj i else ∅
    have left : (∑ i, (restricted i).card) = owners.card * d := by
      simp only [restricted, apply_ite Finset.card, row, card_empty]
      rw [← Finset.sum_filter]
      simp
    have right (v : V) :
        (occurrences restricted v).card ≤ if v ∈ owners.biUnion adj then d else 0 := by
      by_cases on : v ∈ owners.biUnion adj
      · rw [ite_eq_left on, ← column v]
        apply card_le_card
        intro i member
        have original := mem_occurrences.mp member
        by_cases owner : i ∈ owners
        · exact mem_occurrences.mpr (by simpa only [restricted, ite_eq_left owner] using original)
        · simp [restricted, owner] at original
      · rw [ite_eq_right on]
        apply Nat.le_of_eq
        apply Finset.card_eq_zero.mpr
        ext i
        simp only [Finset.notMem_empty, iff_false]
        intro member
        have inside := mem_occurrences.mp member
        by_cases owner : i ∈ owners
        · exact on (mem_biUnion.mpr ⟨i, owner, by simpa only [restricted, ite_eq_left owner] using inside⟩)
        · simp [restricted, owner] at inside
    have total : owners.card * d ≤ (owners.biUnion adj).card * d := calc
      _ = ∑ i, (restricted i).card := left.symm
      _ = ∑ v, (occurrences restricted v).card := (sum_occurrences _).symm
      _ ≤ ∑ v, if v ∈ owners.biUnion adj then d else 0 := Finset.sum_le_sum (fun v _ => right v)
      _ = _ := by
        rw [← Finset.sum_filter, show univ.filter (fun v => v ∈ owners.biUnion adj) = owners.biUnion adj from
          by ext v; simp only [mem_filter, mem_univ, true_and]]
        simp
    exact Nat.le_of_mul_le_mul_right total positive
  obtain ⟨pick, injective, valid⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
  have mass : Fintype.card I * d = Fintype.card V * d := by
    simpa [row, column] using (sum_occurrences adj).symm
  have same : Fintype.card I = Fintype.card V := Nat.eq_of_mul_eq_mul_right positive mass
  have surjective : Function.Surjective pick :=
    ((Fintype.bijective_iff_injective_and_card pick).2 ⟨injective, same⟩).2
  exact ⟨Equiv.ofBijective pick ⟨injective, surjective⟩, valid⟩

/-- A regular incidence family of degree `d` partitions into `d`
perfect matchings. At each row, evaluation at the matchings lists its
incident labels exactly once. -/
theorem exists_regular_incidence_matching_factorization {I V : Type*} [Fintype I] [Fintype V]
    [DecidableEq V] (d : ℕ) (adj : I → Finset V)
    (row : ∀ i, (adj i).card = d) (column : ∀ v, (occurrences adj v).card = d) :
    ∃ layers : Fin d → (I ≃ V), ∀ i,
      Function.Injective (fun c => layers c i) ∧
      Finset.univ.image (fun c => layers c i) = adj i := by
  classical
  induction d generalizing adj with
  | zero =>
    refine ⟨Fin.elim0, fun i => ⟨fun c => Fin.elim0 c, ?_⟩⟩
    simp [Finset.card_eq_zero.mp (row i)]
  | succ d ih =>
    obtain ⟨matching, valid⟩ := exists_perfect_matching_of_regular_incidences adj (Nat.succ_pos _) row column
    let remaining (i : I) := (adj i).erase (matching i)
    have rowRemaining (i : I) : (remaining i).card = d := by
      simp [remaining, card_erase_of_mem (valid i), row]
    have columnRemaining (v : V) : (occurrences remaining v).card = d := by
      have exactSet : occurrences remaining v = (occurrences adj v).erase (matching.symm v) := by
        ext i
        simp only [mem_occurrences, remaining, mem_erase, ne_eq]
        exact and_congr_left fun _ => not_congr (by
          constructor
          · intro eq
            simp [eq]
          · intro eq
            simp [eq])
      have on : matching.symm v ∈ occurrences adj v :=
        mem_occurrences.mpr (by simpa using valid (matching.symm v))
      rw [exactSet, card_erase_of_mem on, column]
      simp
    obtain ⟨prev, hprev⟩ := ih remaining rowRemaining columnRemaining
    let layers : Fin (d + 1) → (I ≃ V) := Fin.lastCases matching prev
    refine ⟨layers, fun i => ⟨?_, ?_⟩⟩
    · have oldMem (c : Fin d) : prev c i ∈ remaining i :=
        (hprev i).2 ▸ mem_image_of_mem _ (mem_univ c)
      intro a b equality
      rcases Fin.eq_castSucc_or_eq_last a with ⟨u, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨v, rfl⟩ | rfl
      · apply congrArg Fin.castSucc ((hprev i).1 _)
        simpa [layers] using equality
      · have apart := (mem_erase.mp (oldMem u)).1
        exact (apart (by simpa [layers] using equality)).elim
      · have apart := (mem_erase.mp (oldMem v)).1
        exact (apart (by simpa [layers] using equality.symm)).elim
      · rfl
    · ext v
      constructor
      · intro on
        obtain ⟨c, _, rfl⟩ := mem_image.mp on
        rcases Fin.eq_castSucc_or_eq_last c with ⟨a, rfl⟩ | rfl
        · have on : prev a i ∈ remaining i := (hprev i).2 ▸ mem_image_of_mem _ (mem_univ a)
          simpa [layers] using (mem_erase.mp on).2
        · simpa [layers] using valid i
      · intro on
        by_cases same : v = matching i
        · exact mem_image.mpr ⟨Fin.last d, mem_univ _, by simp [layers, same]⟩
        · have onOld : v ∈ univ.image (fun c => prev c i) :=
            (hprev i).2.symm ▸ (mem_erase.mpr ⟨same, on⟩ : v ∈ remaining i)
          obtain ⟨a, _, eq⟩ := mem_image.mp onOld
          exact mem_image.mpr ⟨a.castSucc, mem_univ _, by simpa [layers] using eq⟩

private theorem exists_uniform_slots {E A : Type*} [Fintype E] [DecidableEq A]
    (owner : E → A) (slots count : ℕ)
    (sizes : ∀ a, (Finset.univ.filter (fun e => owner e = a)).card = slots * count) :
    ∃ tag : E → Fin slots, ∀ a s,
      (Finset.univ.filter (fun e => (owner e, tag e) = (a, s))).card = count := by
  classical
  let fiber (a : A) := Finset.univ.filter (fun e => owner e = a)
  let code (a : A) : ↥(fiber a) ≃ Fin slots × Fin count :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, sizes])
  let tag (e : E) := (code (owner e) ⟨e, by simp [fiber]⟩).1
  have tagCode {a : A} {e : E} (eq : owner e = a) :
      tag e = (code a ⟨e, by simp [fiber, eq]⟩).1 := by
    subst a
    rfl
  refine ⟨tag, fun a s => ?_⟩
  let recover (k : Fin count) : E := ((code a).symm (s, k)).val
  have inj : Function.Injective recover := fun _ _ h =>
    congrArg Prod.snd ((code a).symm.injective (Subtype.ext h))
  have same : Finset.univ.filter (fun e => (owner e, tag e) = (a, s)) =
      Finset.univ.image recover := by
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · intro eq
      have ownerEq : owner e = a := congrArg Prod.fst eq
      let item : ↥(fiber a) := ⟨e, by simp [fiber, ownerEq]⟩
      have slotEq : (code a item).1 = s := (tagCode ownerEq).symm.trans (congrArg Prod.snd eq)
      refine ⟨(code a item).2, ?_⟩
      change ((code a).symm (s, (code a item).2)).val = e
      rw [← slotEq, Prod.eta, Equiv.symm_apply_apply]
    · rintro ⟨k, rfl⟩
      have ownerEq : owner (recover k) = a := (mem_filter.mp ((code a).symm (s, k)).property).2
      exact Prod.ext ownerEq ((tagCode ownerEq).trans (by
        change (code a ((code a).symm (s, k))).1 = s
        simp))
  rw [same, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private theorem card_fiber_image {E A B : Type*} [Fintype E] [DecidableEq A] [DecidableEq B]
    (left : E → A) (right : E → B)
    (simple : Function.Injective (fun e => (left e, right e))) (a : A) :
    ((Finset.univ.filter (fun e => left e = a)).image right).card =
      (Finset.univ.filter (fun e => left e = a)).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy same
  apply simple
  have xLeft := (mem_filter.mp hx).2
  have yLeft := (mem_filter.mp hy).2
  exact Prod.ext (xLeft.trans yLeft.symm) same

/-- Partition a simple biregular incidence family into colors with
exactly the same number of each color at each endpoint. Only the
total degree of each label is prescribed. -/
theorem exists_balanced_coloring_of_biregular_incidences
    {E I V : Type*} [Fintype E] [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (row : E → I) (column : E → V) (simple : Function.Injective (fun e => (row e, column e)))
    (d l count : ℕ)
    (length : ∀ i, (Finset.univ.filter (fun e => row e = i)).card = l * count)
    (degree : ∀ v, (Finset.univ.filter (fun e => column e = v)).card = d * count) :
    ∃ color : E → Fin count,
      (∀ i c, (Finset.univ.filter (fun e => row e = i ∧ color e = c)).card = l) ∧
      (∀ v c, (Finset.univ.filter (fun e => column e = v ∧ color e = c)).card = d) := by
  classical
  obtain ⟨leftTag, leftSize⟩ := exists_uniform_slots row l count length
  obtain ⟨rightTag, rightSize⟩ := exists_uniform_slots column d count degree
  let left (e : E) := (row e, leftTag e)
  let right (e : E) := (column e, rightTag e)
  have edgeInj : Function.Injective (fun e => (left e, right e)) := fun _ _ h =>
    simple (Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h))
  have edgeInjRev : Function.Injective (fun e => (right e, left e)) :=
    fun _ _ h => edgeInj (congrArg Prod.swap h)
  let adj (a : I × Fin l) := (Finset.univ.filter (fun e => left e = a)).image right
  have member (a : I × Fin l) (b : V × Fin d) :
      b ∈ adj a ↔ ∃ e, left e = a ∧ right e = b := by
    simp only [adj, mem_image, mem_filter, mem_univ, true_and]
  have adjSize (a : I × Fin l) : (adj a).card = count :=
    (card_fiber_image left right edgeInj a).trans (leftSize a.1 a.2)
  have occSize (b : V × Fin d) : (occurrences adj b).card = count := by
    have same : occurrences adj b = (Finset.univ.filter (fun e => right e = b)).image left := by
      ext a
      simp only [mem_occurrences, member, mem_image, mem_filter, mem_univ, true_and, and_comm]
    rw [same, card_fiber_image right left edgeInjRev b]
    exact rightSize b.1 b.2
  obtain ⟨layers, exactNeighbors⟩ :=
    exists_regular_incidence_matching_factorization count adj adjSize occSize
  have hit (e : E) : ∃ c : Fin count, layers c (left e) = right e := by
    have isNeighbor : right e ∈ adj (left e) := (member _ _).mpr ⟨e, rfl, rfl⟩
    rw [← (exactNeighbors (left e)).2] at isNeighbor
    obtain ⟨c, _, equal⟩ := mem_image.mp isNeighbor
    exact ⟨c, equal⟩
  let color (e : E) := Classical.choose (hit e)
  have rule (e : E) (c : Fin count) : color e = c ↔ layers c (left e) = right e := by
    have chosen : layers (color e) (left e) = right e := Classical.choose_spec (hit e)
    exact ⟨fun h => h ▸ chosen, fun h => (exactNeighbors (left e)).1 (chosen.trans h.symm)⟩
  have matchEdge (a : I × Fin l) (c : Fin count) : ∃ e, left e = a ∧ right e = layers c a := by
    apply (member _ _).mp
    rw [← (exactNeighbors a).2]
    exact mem_image_of_mem _ (mem_univ c)
  refine ⟨color, ?_, ?_⟩
  · intro i c
    calc
      _ = (Finset.univ : Finset (Fin l)).card := by
        apply Finset.card_bij (fun e _ => leftTag e)
        · intro e h
          exact mem_univ _
        · intro e he f hf eq
          have em := (mem_filter.mp he).2
          have fm := (mem_filter.mp hf).2
          have same : left e = left f := Prod.ext (em.1.trans fm.1.symm) eq
          apply edgeInj
          exact Prod.ext same (((rule e c).mp em.2).symm.trans
            ((congrArg (layers c) same).trans ((rule f c).mp fm.2)))
        · intro a _
          obtain ⟨e, leftEq, rightEq⟩ := matchEdge (i, a) c
          have isColor : color e = c := (rule _ _).mpr (by rw [leftEq, rightEq])
          exact ⟨e, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst leftEq, isColor⟩, congrArg Prod.snd leftEq⟩
      _ = _ := by simp
  · intro v c
    calc
      _ = (Finset.univ : Finset (Fin d)).card := by
        apply Finset.card_bij (fun e _ => rightTag e)
        · intro e h
          exact mem_univ _
        · intro e he f hf eq
          have em := (mem_filter.mp he).2
          have fm := (mem_filter.mp hf).2
          have same : right e = right f := Prod.ext (em.1.trans fm.1.symm) eq
          have leftSame : left e = left f := (layers c).injective
            (((rule e c).mp em.2).trans (same.trans ((rule f c).mp fm.2).symm))
          exact edgeInj (Prod.ext leftSame same)
        · intro a _
          let b := (v, a)
          obtain ⟨e, leftEq, rightEq⟩ := matchEdge ((layers c).symm b) c
          rw [Equiv.apply_symm_apply] at rightEq
          have isColor : color e = c := (rule _ _).mpr (by rw [leftEq, rightEq, Equiv.apply_symm_apply])
          exact ⟨e, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst rightEq, isColor⟩, congrArg Prod.snd rightEq⟩
      _ = _ := by simp

end OnlineReachabilityPreservers
