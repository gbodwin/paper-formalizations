import VFTEmulators.VarChargeTests
namespace VFTEmulators.Inter
open Finset Live Length
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [Fintype V] [protocol : PathRule V] [DecidableEq B] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Length.Tape V d k)
local notation "S" => var_span X f b hd t

local notation "N" => Fintype.card V

def var_Quiet (L : ℕ) := ∀ C ∈ Record.book V f k L (S).card, ∀ i : Fin k,
    var_accurate X f k b (full hd t) (t i) C →
      (var_tests X f b hd t C i).card < d^i.val*((S).card/(2048*k^2)+12*L)

variable {X f b hd t}
variable {D : View B (var_span X f b hd t) k} {L : ℕ}

omit [DecidableEq B] in
theorem var_room (size : D.G.card = (S).card) (hl : N+1 ≤ 2^L) :
    D.G.card*(N*N) < 2^(8*L) := by
  have g := Dual.graph_order S
  rw [size,mul_comm 8,pow_mul]
  calc
    _ ≤ (N*N)*(N*N) := Nat.mul_le_mul_right _ g
    _ = N^4 := by ring
    _ < (N+1)^4 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ _ := (Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right (by positivity) (by decide))

variable [Fintype B]
theorem var_sparse (real : var_Realizes X f b hd t D)
    (pk : 0 < k) (hf : 0 < f) (df : 4*f ≤ d) (pl : 0 < L)
    (hl : N+1 ≤ 2^L)
    (large : N*(2*((scale k (8*L) L)^k*f^(k/2))) < d^k)
    (width : 32*k*d*Fintype.card B ≤ 2*D.G.card+32*k*d*N)
    (ok : var_Quiet X f b hd t L) (big : 16384*k^2*L ≤ (S).card) :
    (S).card ≤ 16*k*d*N := by
  have pr : 0 < 8*L := by positivity
  have sm := fun e (he : e ∈ S) => ((var_actualRecord X f b hd t).witness e he).1
  obtain ⟨C,hC,inc,ac,pick⟩ := select D (var_faults X f b hd t)
    (fun e _ => real.fault e) sm pk pr pl hf (var_room real.size hl)
  have recd := var_liftRecord real
  have trueCode := var_honest X f b hd t inc ac
  have block := var_noLater real inc pick
  let P := var_charges X f b hd t D C
  have budget : ∀ j, 16*k^2*(∑ e ∈ D.G, (P e j).card) ≤ D.G.card*d^j.val := by
    intro j
    rw [real.size]
    apply Record.toBudget big (ok C hC j (trueCode j))
    exact (var_chargeBound D C j).trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [← real.size]
  apply Record.spannerSize ⟨0,hd⟩ pk df (record_loopfree recd) D.inj width recd _ _
    budget (capacity D pk pr pl hf block) large
  · intro e he
    change ({leftEnd D.π e,rightEnd D.π e} : Finset V).card = 2
    simp [(recd.input_edge e he).1]
  intro e _ j W h
  exact (mem_filter.mp h).2



omit [Fintype B] [DecidableEq B] in
theorem var_spanner (pk : 0 < k) (hf : 0 < f) (df : 4*f ≤ d) (pl : 0 < L)
    (hl : N+1 ≤ 2^L)
    (large : N*(2*((scale k (8*L) L)^k*f^(k/2))) < d^k)
    (ok : var_Quiet X f (32*k*d) hd t L) :
    (var_span X f (32*k*d) hd t).card ≤ limit k d N L := by
  by_cases big : 16384*k^2*L ≤ (var_span X f (32*k*d) hd t).card
  · have width := bucket_bound (32*k*d) _ (var_nodup X f (32*k*d) hd t)
    rw [← partitioned_size (32*k*d)] at width
    exact (var_sparse (var_realized X f (32*k*d) hd t) pk hf df pl hl large width ok big).trans
      (le_max_left ..)
  exact le_trans (le_of_not_ge big) (le_max_right ..)
end
end VFTEmulators.Inter
