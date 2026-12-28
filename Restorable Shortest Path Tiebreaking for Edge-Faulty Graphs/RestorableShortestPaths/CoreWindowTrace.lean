import RestorableShortestPaths.CoreWindowLive
import RestorableShortestPaths.DelaySchedule

/-!
# Congestion of bounded searches

Each independent search broadcasts once at most per vertex. A single
vertex queue therefore accounts for all its ports. The fixed-trace
delay lemma applies after the graph, the weights and the earlier draws
have been fixed. No vertex needs to generate this proof-only trace.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {m n bits d q k c cap t : Nat} {i : Fin m} {x : Fin n}
  {J : Jobs n bits m} {a : Shift m q}

def participants (J : Jobs n bits m) (x : Fin n) :=
  present (fun i => (J i).offset x)

def trace (J : Jobs n bits m) (d : Nat) : Schedule.Trace n m d :=
  fun x i => Finset.univ.filter fun j => ((J i).output j.val x).isSome

@[simp] theorem mem_trace {j : Fin d} :
    j ∈ trace J d x i ↔ ((J i).output j.val x).isSome = true := by simp [trace]

theorem active_of_send (h : ((J i).output t x).isSome = true) : i ∈ participants J x := by
  obtain ⟨_,hp⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨d,_,hd,_⟩ := send_iff.mp hp
  exact mem_present.mpr (Option.isSome_iff_exists.mpr ⟨d,hd⟩)

theorem trace_sum (J : Jobs n bits m) (x : Fin n) (d : Nat) :
    ∑ i, (trace J d x i).card ≤ (participants J x).card := by
  have hsum : ∑ i, (trace J d x i).card =
      ∑ i ∈ participants J x, (trace J d x i).card := by
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro i _ hi
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun j hj =>
      hi (active_of_send (mem_trace.mp hj)))
  rw [hsum]
  calc
    _ ≤ ∑ _ ∈ participants J x, 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.card_le_one_iff.mpr
      intro u v hu hv
      obtain ⟨_,hu'⟩ := Option.isSome_iff_exists.mp (mem_trace.mp hu)
      obtain ⟨_,hv'⟩ := Option.isSome_iff_exists.mp (mem_trace.mp hv)
      exact Fin.ext ((J i).once hu' hv')
    _ = _ := by simp

theorem active_eq (J : Jobs n bits m) (d t : Nat) (a : Shift m q) (x : Fin n) :
    present (transmit J d t a (ideal J d t a) x) = Schedule.active (trace J d) a x t := by
  ext i
  rw [transmit_iff,Schedule.mem_active]
  constructor
  · rintro ⟨hon,hh⟩
    unfold On at hon
    exact ⟨⟨t-(a i).val,by omega⟩,mem_trace.mpr hh,by simp;omega⟩
  · rintro ⟨r,hr,he⟩
    refine ⟨by unfold On;omega,?_⟩
    rw [show t - (a i).val = r.val by omega]
    exact mem_trace.mp hr

theorem no_overflow (h : a ∉ Schedule.bad (trace J d) q cap) : NoOverflow J d cap a := by
  intro t ht x
  rw [active_eq]
  exact Nat.le_of_not_gt fun hl => h (Schedule.mem_bad.mpr ⟨x,⟨t,ht⟩,hl.le⟩)

theorem deterministic (d : Nat) (a : Shift m q)
    (hc : ∀ x, (participants J x).card ≤ cap) : NoOverflow J d cap a := by
  intro t _ x
  apply Nat.le_trans _ (hc x)
  apply Finset.card_le_card
  exact fun _ hh => active_of_send (transmit_iff.mp hh).2

theorem shift_often (hq : 0 < q) (hk : 0 < k)
    (hc : ∀ x, (participants J x).card ≤ q)
    (he : n*(d+q)*n^c ≤ 2^k) :
    Usually n c (fun a : Shift m q => NoOverflow J d (3*k) a) := by
  classical
  have htr (x : Fin n) : ∑ i, (trace J d x i).card ≤ q*k :=
    (trace_sum J x d).trans ((hc x).trans (Nat.le_mul_of_pos_right _ hk))
  unfold Usually
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply Nat.le_trans _ (Schedule.whp (trace J d) hq htr he)
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro a ha
  exact Classical.byContradiction (fun hn => (Finset.mem_filter.mp ha).2 (no_overflow hn))

end RestorableShortestPaths.Distributed.Truncated
