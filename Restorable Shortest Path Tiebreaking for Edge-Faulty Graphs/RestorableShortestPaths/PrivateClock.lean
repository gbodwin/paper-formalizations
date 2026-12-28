import RestorableShortestPaths.BlackBox
import RestorableShortestPaths.LocalCover
import RestorableShortestPaths.PrivateCongestion

/-! # Local launch times from covered clusters

The eligible set of copies at (v,r+1) is contained in the eligible set at
each neighboring (u,r). Earliest offsets therefore increase along every
possible causal dependency. A node can evaluate its clock from the seeds
of the clusters it belongs to and its own covered-ball bits.
-/

namespace RestorableShortestPaths.Schedule.Private

open Padding.Local (copies)
open Padding.Flood (Ports)
variable {n L N h m k d Q : Nat} [NeZero h] [Fact N.Prime]
variable {A : Ports n}

def time (A : Ports n) (root : Fin L → Fin n → Fin n) (Q : Nat)
    (id : Fin m → Fin N) (seed : Tape (L*n) k N) : BlackBox.Times n m :=
  fun j v r => r+earliest (h := h) Q (copies A root v r) (words seed id j)

omit [Fact N.Prime] in
theorem min_mono {C : Nat} (a : Fin C → Fin N) {S T : Finset (Fin C)}
    (hs : S.Nonempty) (hst : S ⊆ T) :
    earliest (h := h) Q T a ≤ earliest (h := h) Q S a := by
  have ht := hs.mono hst
  simp only [earliest,dite_eq_left hs,dite_eq_left ht]
  apply Buckets.delay_mono
  apply Finset.min'_le
  exact Finset.image_subset_image hst (Finset.min'_mem _ _)

theorem max_time (root : Fin L → Fin n → Fin n) (id : Fin m → Fin N) (seed : Tape (L*n) k N)
    (j : Fin m) (v : Fin n) (r : Nat) :
    time (h := h) A root Q id seed j v r ≤ r+Q := by
  unfold time earliest
  split
  · exact Nat.add_le_add_left (Buckets.delay_bound _ _) _
  · omega

theorem next (root : Fin L → Fin n → Fin n) (id : Fin m → Fin N) (seed : Tape (L*n) k N)
    {u v : Fin n} (hu : u=v ∨ u∈A v) (r : Nat) (hj : (copies A root v (r+1)).Nonempty)
    (j : Fin m) :
    time (h := h) A root Q id seed j u r < time (h := h) A root Q id seed j v (r+1) := by
  have hm := min_mono (h := h) (Q := Q) (words seed id j) hj (Padding.Local.nested root r hu)
  unfold time
  omega

theorem before (root : Fin L → Fin n → Fin n) (id : Fin m → Fin N) (seed : Tape (L*n) k N)
    (hcover : ∀ v r, r ≤ d → (copies A root v r).Nonempty)
    (i : Fin m) {u v : Fin n} (hu : u=v ∨ u∈A v) {r s : Nat} (hrs : r < s) (hs : s ≤ d) :
    time (h := h) A root Q id seed i u r < time (h := h) A root Q id seed i v s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hrs) with hh|rfl
    · exact (ih hh (by omega)).trans (next root id seed (Or.inl rfl) s (hcover v (s+1) hs) i)
    · exact next root id seed hu _ (hcover v _ hs) i

variable {S P : Type*}

def trace (B : BlackBox.Program n m S P) (A : Ports n) (d : Nat) (u v : Fin n) (i : Fin m) :=
  Finset.univ.filter (fun r : Fin d => (B.send i r.val u v (BlackBox.alone B A i r.val u)).isSome)

/-- On a good cover, each individual process sends on a given port at most
once per phase. Projecting the active tagged sends onto their job IDs is
then injective. This connects the counting proof to the serializer. -/
theorem active_bound (root : Fin L → Fin n → Fin n) (id : Fin m → Fin N) (seed : Tape (L*n) k N)
    (B : BlackBox.Program n m S P) (hcover : ∀ v r, r ≤ d → (copies A root v r).Nonempty)
    (u v : Fin n) (t : Nat) :
    let T := time (h := h) A root Q id seed
    let S' := BlackBox.active (BlackBox.idealOffer (d := d) B A T t u v)
    let F := fun i : Fin m => due (h := h) Q t (trace B A d u v i) (fun r => copies A root u r.val)
    S'.card ≤ (Moment.marks (event id F) seed).card := by
  classical
  intro T S' F
  have ha (z : BlackBox.Key m d) (hz : z ∈ S') :
      let (i,r) := BlackBox.decode z
      T i u r.val = t ∧ r ∈ trace B A d u v i := by
    have hm := (Finset.mem_filter.mp hz).2
    change (BlackBox.idealOffer B A T t u v z).isSome = true at hm
    simp only [BlackBox.idealOffer] at hm
    split at hm
    next he =>
      exact ⟨he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
    · contradiction
  apply Finset.card_le_card_of_injOn (fun z => (BlackBox.decode z).1)
  · intro z hz
    obtain ⟨ht,hr⟩ := ha z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨_,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact (Nat.add_comm ..).trans ht
  · intro z hz w hw hej
    have ht := (ha z hz).1
    have ht' := (ha w hw).1
    change (BlackBox.decode z).1 = (BlackBox.decode w).1 at hej
    change T (BlackBox.decode w).1 u (BlackBox.decode w).2.val = t at ht'
    rw [← hej] at ht'
    have hr : (BlackBox.decode z).2 = (BlackBox.decode w).2 := by
      apply Fin.ext
      rcases lt_trichotomy (BlackBox.decode z).2.val (BlackBox.decode w).2.val with he|he|he
      · exact False.elim ((before (h := h) (Q := Q) root id seed hcover _ (Or.inl (rfl : u=u)) he
          (BlackBox.decode w).2.isLt.le).ne (ht.trans ht'.symm))
      · exact he
      · exact False.elim ((before (h := h) (Q := Q) root id seed hcover _ (Or.inl (rfl : u=u)) he
          (BlackBox.decode z).2.isLt.le).ne (ht'.trans ht.symm))
    exact finProdFinEquiv.symm.injective (Prod.ext hej hr)

end RestorableShortestPaths.Schedule.Private
