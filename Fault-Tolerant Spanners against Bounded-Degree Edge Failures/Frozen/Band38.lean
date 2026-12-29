prelude
import Couple38
namespace Band38
open LocalGraph JointCover Sample PairLaw Rounding Isolate38
variable {n b W P Q : Nat}

def Band (W : Nat) (f : State n) := Covered f ∧ Fits f W

theorem increasing {f g : State n} (h : Le f g) (x : V n) :
    load id (graph f) x ≤ load id (graph g) x := by
  rw [valence,valence]
  apply (show (adj f x).Nodup from (row_nd x).filter _).length_le_of_subset
  intro z hz
  obtain ⟨ne,hz⟩ := (neighbors _ _ _).mp hz
  exact (neighbors _ _ _).mpr ⟨ne,h _ hz⟩

theorem upperLoss (hb : 0 < b) (hn : 4*b*(W+1) ≤ n-1) (x : V n) :
    count (ER n 1 b) (fun f => Fits f W) * 2^W ≤ (ER n 1 b).length*2 := by
  have h := Coins.lower (k := W+1) (row_nd x) (degree_law hb x) hb
    (by rw [row_len];exact hn)
  apply Nat.le_trans _ (Nat.le_trans h (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)))
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ W))
  apply mono
  intro f _
  by_cases fit : Fits f W
  · have hx : Coins.points (row x) (LocalGraph.unit x) f < W+1 := by
      have hh := fit x
      rw [valence] at hh
      exact Nat.lt_succ_of_le hh
    rw [yes fit,yes hx];exact Nat.le_refl _
  · rw [no fit];exact Nat.zero_le _

theorem allRates (hw : 0 < W) (hb : b = 2^(3*(10*W))) (hn : n=10*W*b)
    (hp : P ≤ Q) (hq : 0 < Q) :
    count (ER n P Q) (Band W) * 2^W ≤ (ER n P Q).length*2 := by
  have hk : 0 < 10*W := by omega
  have bp : 0 < b := hb.symm ▸ Nat.pow_pos (by decide)
  have np : 0 < n := hn.symm ▸ Nat.mul_pos hk bp
  rcases Nat.le_total (P*b) Q with low|high
  · have h : count (ER n 1 b) Covered * 2^W ≤ (ER n 1 b).length*2 := by
      rw [Nat.mul_comm _ 2]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (by omega : W ≤ 10*W))) (late hk hb hn)
    exact relate (p := Band W) (q := Covered) (K := 2^W) (J := 2)
      hp bp (by simpa using low) hq bp true
      (fun f g le ok x => Nat.lt_of_lt_of_le (ok.1 x) (increasing le _)) h
  · have hm : 4*b*(W+1) ≤ n-1 := by
      have lt := Nat.mul_lt_mul_of_pos_right (by omega : 4*(W+1) < 10*W) bp
      rw [Nat.mul_right_comm 4,← hn] at lt
      omega
    exact relate (p := fun f => Fits f W) (q := Band W) (K := 2^W) (J := 2)
      bp hp (by rw [Nat.one_mul,Nat.mul_comm b];exact high) bp hq false
      (fun f g le ok x => Nat.le_trans (increasing le x) (ok.2 x)) (upperLoss bp hm ⟨0,np⟩)

theorem growth (hw : 0 < W) (hb : b = 2^(3*(10*W))) (hn : n=10*W*b) :
    30*W ≤ n.log2 ∧ n.log2 ≤ 40*W := by
  have hi : 10*W ≤ 2^(10*W) := Nat.le_of_lt Nat.lt_two_pow_self
  have bp : 0 < b := hb.symm ▸ Nat.pow_pos (by decide)
  have np : 0 < n := hn.symm ▸ Nat.mul_pos (by omega) bp
  constructor
  · apply (Nat.le_log2 (by omega : n ≠ 0)).mpr
    rw [show 30*W=3*(10*W) by omega,← hb,hn]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · have ht : n ≤ 2^(40*W) := by
      rw [hn,hb,show 40*W=10*W+3*(10*W) by omega,Nat.pow_add]
      exact Nat.mul_le_mul_right _ hi
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_trans (Nat.log2_self_le (by omega : n ≠ 0)) ht)
end Band38
