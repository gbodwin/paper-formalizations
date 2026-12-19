import OnlineReachabilityPreservers.ShoreTailRoom

/-! Put any nonnegative integer weights on starting vertices. For each
marked incidence charge all starts preceding it in its source block
against all destinations on external paths of the source. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour HalfCrossing Comparison RowBand
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M r T : ℕ} {src rows : Family n p}

def opening (src : Family n p) (W : ℕ) (x : Fin n) (t : Fin p × Fin n) :=
  Before src t.1 x t.2 ∧ block src W t.1 x = block src W t.1 t.2

noncomputable def charge (src : Family n p) (W : ℕ) (c : Fin n → ℕ) (t : Fin p × Fin n) :=
  ∑ x, if opening src W x t then c x * (tails src t).card else 0

noncomputable def capacity (src : Family n p) (c : Fin n → ℕ) :=
  ∑ x, c x * (n - (direct src x).card)

theorem weighted_bound (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (S : Finset (Fin p × Fin n))
    (go : ∀ t ∈ S, CanPlay (turnRole src src W false) 4 t.1 t.2) (c : Fin n → ℕ) :
    ∑ t ∈ S, charge src W c t ≤ capacity src c := by
  unfold charge capacity
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter,← mul_sum]
  apply Nat.mul_le_mul_left
  have step t (on : t ∈ S.filter (opening src W x)) : StrongStep src t.1 x t.2 := by
    obtain ⟨hit,a,b⟩ := mem_filter.mp on
    exact strong_local ss (fun _ => List.Sublist.refl _) (go t hit) a b
  have le := tail_room free one _ step
  exact Nat.le_sub_of_add_le' le

noncomputable def clipped (src : Family n p) (W : ℕ) (c : Fin n → ℕ) (T : ℕ) :=
  ∑ t ∈ pieceIncidences src univ, min T (charge src W c t)

theorem clipped_bound (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (fail : ¬ Flat n p 6 M (Crest.fee (roleCost 4 r))) (c : Fin n → ℕ) (pt : 0 < T) :
    r * clipped src (M/p) c T < M*T + r * capacity src c := by
  obtain ⟨kept,part,good,low⟩ := (turn_realized ss src (M/p) false).drop _ ss free one hp long
    cap (fun _ => List.Sublist.refl _) (by decide : 0 < 4) fail
  let S := pieceIncidences src univ
  let A := pieceIncidences kept univ
  have sub : A ⊆ S := by
    intro t on
    obtain ⟨m,h⟩ := mem_pieceIncidences.mp on
    exact mem_pieceIncidences.mpr ⟨m,(part _).subset h⟩
  have ac : A.card = mass kept := pieceIncidences_card (fun i => (part i).nodup (ss i)) univ
  have sc : S.card = mass src := pieceIncidences_card ss univ
  have bound := weighted_bound ss free one A
    (W:=M/p) (fun t on => good _ _ (mem_pieceIncidences.mp on).2) c
  have miss : r * (S \ A).card < M := by
    have eq := card_sdiff_add_card_eq_card sub
    rw [ac,sc] at eq
    rw [← eq,mul_add] at low
    omega
  have split : clipped src (M/p) c T ≤ (S \ A).card*T + capacity src c := by
    unfold clipped
    rw [← sum_sdiff sub]
    apply Nat.add_le_add
    · simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=S \ A)
        (fun t _ => min_le_left T (charge src (M/p) c t))
    exact (sum_le_sum fun t _ => min_le_right T (charge src (M/p) c t)).trans bound
  apply lt_of_le_of_lt (Nat.mul_le_mul_left r split)
  rw [mul_add,← mul_assoc]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right miss pt) _

end OnlineReachabilityPreservers.Shore
