import RestorableShortestPaths.PrivateClock
import RestorableShortestPaths.SeedBroadcast

/-! # From independent cluster seeds to a completed black-box run

Condition on a padded cover. The union bound ranges over physical directed
ports and phases. Outside this single bad set every local output equals its
standalone value. Disconnected graphs and silent ports are included.
-/

namespace RestorableShortestPaths.Schedule.Private

open Padding.Flood (Ports)
open Padding.Local (copies)
variable {n L N h m k d Q : Nat} [NeZero h] [Fact N.Prime] {A : Ports n} {S P : Type*}

abbrev Sites (n horizon : Nat) := (Fin n × Fin n) × Fin horizon

def blocked (B : BlackBox.Program n m S P) (A : Ports n) (root : Fin L → Fin n → Fin n)
    (id : Fin m → Fin N) (d Q : Nat) : Finset (Tape (L*n) k N) :=
  Finset.univ.biUnion fun z : Sites n (d+Q+1) =>
    if z.1.1 ∈ A z.1.2 then
      portBad (h := h) id Q z.2.val (trace B A d z.1.1 z.1.2) (fun _ r => copies A root z.1.1 r.val)
    else ∅

def Dense (A : Ports n) (root : Fin L → Fin n → Fin n) (h d : Nat) :=
  ∀ v r, r ≤ d → h ≤ (copies A root v r).card ∧ (copies A root v r).card ≤ 8*h

theorem blocked_count (B : BlackBox.Program n m S P) (root : Fin L → Fin n → Fin n)
    (id : Fin m → Fin N) (hid : Function.Injective id) (cover : Dense A root h d)
    (hc : ∀ u v, u ∈ A v → 16*(∑ i, (trace B A d u v i).card) ≤ k*Q)
    (hk : 0 < k) (hQ : 0 < Q) (hN : Q*h ≤ N) :
    (blocked (h := h) (k := k) B A root id d Q).card*2^k ≤
      n*n*(d+Q+1)*Fintype.card (Tape (L*n) k N) := by
  let bad (z : Sites n (d+Q+1)) :=
    if z.1.1 ∈ A z.1.2 then
      portBad (h := h) (k := k) id Q z.2.val (trace B A d z.1.1 z.1.2) (fun _ r => copies A root z.1.1 r.val)
    else ∅
  have he (z : Sites n (d+Q+1)) : (bad z).card*2^k ≤ Fintype.card (Tape (L*n) k N) := by
    unfold bad
    split
    next ha =>
      exact port_tail id hid _ _ _ (hc _ _ ha) hk hQ hN
        (fun _ r _ => cover _ r.val r.isLt.le)
    · simp
  calc
    _ ≤ (∑ z, (bad z).card)*2^k := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ z, (bad z).card*2^k := Finset.sum_mul ..
    _ ≤ ∑ _z : Sites n (d+Q+1), Fintype.card (Tape (L*n) k N) := Finset.sum_le_sum (fun z _ => he z)
    _ = _ := by simp [Sites,Fintype.card_prod]

theorem run_fits (B : BlackBox.Program n m S P) (root : Fin L → Fin n → Fin n) (id : Fin m → Fin N)
    (cover : Dense A root h d) (seed : Tape (L*n) k N) (hs : seed ∉ blocked (h := h) B A root id d Q) :
    BlackBox.Fits B A (time (h := h) A root Q id seed) d (3*k) := by
  classical
  intro t u v huv
  let T := time (h := h) A root Q id seed
  by_cases ht : t < d+Q+1
  · have hz := active_bound (h := h) root id seed B
      (fun v r hr => Finset.card_pos.mp ((NeZero.pos h).trans_le (cover v r hr).1)) u v t (Q := Q)
    apply hz.trans
    apply Nat.le_of_lt
    apply Nat.lt_of_not_ge
    intro hh
    apply hs
    apply Finset.mem_biUnion.mpr
    refine ⟨((u,v),⟨t,ht⟩),Finset.mem_univ _,?_⟩
    simp only [ite_eq_left huv]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
  · have he : BlackBox.active (BlackBox.idealOffer (d := d) B A T t u v) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      have hh := (Finset.mem_filter.mp hz).2
      have hmax := max_time (h := h) (A := A) root id seed (BlackBox.decode z).1 u (BlackBox.decode z).2.val (Q := Q)
      have hfin := (BlackBox.decode z).2.isLt
      have hne : T (BlackBox.decode z).1 u (BlackBox.decode z).2.val ≠ t := by
        change T (BlackBox.decode z).1 u (BlackBox.decode z).2.val ≤ _ at hmax
        omega
      simp only [BlackBox.idealOffer,ite_eq_right hne,Option.isSome_none,Bool.false_eq_true] at hh
    rw [show BlackBox.active (BlackBox.idealOffer (d := d) B A (time (h := h) A root Q id seed) t u v) = ∅ from he]
    simp

theorem run_output (B : BlackBox.Program n m S P) (root : Fin L → Fin n → Fin n) (id : Fin m → Fin N)
    (cover : Dense A root h d) (seed : Tape (L*n) k N) (hs : seed ∉ blocked (h := h) B A root id d Q)
    (i : Fin m) (v : Fin n) :
    let T := time (h := h) A root Q id seed
    BlackBox.localState B A (BlackBox.run B A T d (3*k) (T i v d)) i v d = BlackBox.alone B A i d v := by
  apply BlackBox.output _ _ _ _ _ (run_fits B root id cover seed hs)
  exact fun j u v r s hu hrs hs => before (h := h) root id seed
    (fun v r hr => Finset.card_pos.mp ((NeZero.pos h).trans_le (cover v r hr).1))
    j (Or.inr hu) hrs hs

end RestorableShortestPaths.Schedule.Private
