import RestorableShortestPaths.DelayMinimum
import RestorableShortestPaths.ClusterSeed
import RestorableShortestPaths.LimitedMoment

/-! # Congestion under locally shared short seeds

Each time-expanded transmission can use a different set of eligible
clusters. The earliest eligible offset determines its phase. Evaluating
a degree-bounded polynomial at distinct process identifiers gives the
required joint law without communicating one seed for each process.
-/

namespace RestorableShortestPaths.Schedule.Private

variable {h C N Q d k m : Nat} [NeZero h] [NeZero N]

def earliest (Q : Nat) (T : Finset (Fin C)) (a : Fin C → Fin N) : Nat :=
  if hn : T.Nonempty then Buckets.delay h N Q ((T.image a).min' (hn.image _)) else 0

theorem earliest_count (T : Finset (Fin C)) (hm : h ≤ T.card) (hM : T.card ≤ 8*h)
    (hQ : Q*h ≤ N) (z : Nat) :
    (Finset.univ.filter fun a : Fin C → Fin N => earliest (h := h) Q T a = z).card * Q ≤
      16*N^C := by
  classical
  have hpos : 0 < T.card := (NeZero.pos h).trans_le hm
  let _ : NeZero T.card := ⟨hpos.ne'⟩
  let e := T.equivFin.symm
  let f (i : Fin T.card) : Fin C := (e i).val
  have hfin := Buckets.earliest_mass hm hM Q z hQ
  let B := Finset.univ.filter (fun a : Fin T.card → Fin N => Buckets.delay h N Q (Buckets.minimum a) = z)
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  have hr := Buckets.restriction_bound f hi B
  have he (a : Fin C → Fin N) : (T.image a).min' ((Finset.card_pos.mp hpos).image _) =
      Buckets.minimum (fun i => a (f i)) := by
    apply le_antisymm
    · obtain ⟨i,hi'⟩ := Buckets.attained (fun i => a (f i))
      rw [← hi']
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_,(e i).property,rfl⟩)
    · obtain ⟨v,hv,hh⟩ := Finset.mem_image.mp
        (Finset.min'_mem (T.image a) ((Finset.card_pos.mp hpos).image _))
      obtain ⟨i,hi'⟩ := e.surjective ⟨v,hv⟩
      have hf : f i = v := congrArg Subtype.val hi'
      rw [← hh,← hf]
      exact Buckets.minimum_le _ i
  have hs : (Finset.univ.filter fun a : Fin C → Fin N => earliest (h := h) Q T a = z) ⊆
      (Finset.univ.filter fun a : Fin C → Fin N => (fun i => a (f i)) ∈ B) := by
    intro a ha
    have hh := (Finset.mem_filter.mp ha).2
    simp only [earliest,dite_eq_left (Finset.card_pos.mp hpos),he] at hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩
  have hC : T.card ≤ C := by simpa using T.card_le_univ
  calc
    _ ≤ (B.card*N^(C-T.card))*Q := Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans hr)
    _ = (B.card*Q)*N^(C-T.card) := by ring
    _ ≤ (16*N^T.card)*N^(C-T.card) := Nat.mul_le_mul_right _ hfin
    _ = _ := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hC]

/-- All logical sends of one job on a fixed port potentially eligible for
one physical phase. A union bound handles multiple sends and changing clusters. -/
def due (Q phase : Nat) (s : Finset (Fin d)) (valid : Fin d → Finset (Fin C)) :
    Finset (Fin C → Fin N) :=
  s.biUnion fun r => Finset.univ.filter fun a =>
    earliest (h := h) Q (valid r) a+r.val = phase

theorem due_count (phase : Nat) (s : Finset (Fin d)) (v : Fin d → Finset (Fin C))
    (hm : ∀ r ∈ s, h ≤ (v r).card ∧ (v r).card ≤ 8*h) (hQ : Q*h ≤ N) :
    (due (h := h) (N := N) Q phase s v).card*Q ≤ (16*s.card)*N^C := by
  classical
  let B (r : Fin d) := Finset.univ.filter (fun a : Fin C → Fin N =>
    earliest (h := h) Q (v r) a+r.val = phase)
  have he (r : Fin d) (hr : r ∈ s) : (B r).card*Q ≤ 16*N^C := by
    have hs : B r ⊆ Finset.univ.filter (fun a : Fin C → Fin N =>
        earliest (h := h) Q (v r) a = phase-r.val) := by
      intro a ha
      have hh := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans
      (earliest_count _ (hm r hr).1 (hm r hr).2 hQ _)
  calc
    _ ≤ (∑ r ∈ s, (B r).card)*Q := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ r ∈ s, (B r).card*Q := Finset.sum_mul ..
    _ ≤ ∑ _ ∈ s, 16*N^C := Finset.sum_le_sum he
    _ = _ := by simp;ring

end RestorableShortestPaths.Schedule.Private
