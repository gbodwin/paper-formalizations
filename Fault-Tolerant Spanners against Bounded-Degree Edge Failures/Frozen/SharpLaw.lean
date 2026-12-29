prelude
import SharpMoment
namespace Sharp
open JointCover LocalGraph Coins Sample TraceBound
variable {n N b u m j q k W t : Nat} {f : State n}

structure Regime (n N b u m j q k : Nat) : Prop where
  bp : 0 < b
  even : ∃ e, b = 2*e
  low : 16*b*u+1 ≤ n
  high : n ≤ 20*b*u
  order : n ≤ N
  power : ∃ i, m = 2^i
  log : 8*(N.log2+1)+2 ≤ j
  degree : j ≤ u
  ml : 20*u ≤ m
  mh : m ≤ 40*u
  scale : 3000 ≤ k
  rate : 2 ≤ q
  mix : 5*2^k*q*q ≤ u

theorem small (h : Regime n N b u m j q k) (x : V n) :
    Sample.count (samples n b) (fun f => WalkMix.deg f x < 4*u)*2^j ≤ (samples n b).length := by
  have hl : 4*b*(4*u) ≤ (LocalGraph.row x).length := by
    rw [row_len,show 4*b*(4*u)=16*b*u by rw [show 16=4*4 by decide]; ac_rfl]
    have := h.low; omega
  apply Nat.le_trans _ (lower (row_nd x) (degree_law h.bp x) h.bp hl)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := h.degree; omega))

theorem big (h : Regime n N b u m j q k) (x : V n) :
    Sample.count (samples n b) (fun f => 41*u < WalkMix.deg f x)*2^j ≤ (samples n b).length := by
  obtain ⟨d,rfl⟩ := h.even
  have he : (LocalGraph.row x).length ≤ d*(40*u) := by
    rw [row_len]
    apply Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans h.high (Nat.le_of_eq _))
    rw [show 40=20*2 by decide]; ac_rfl
  apply Nat.le_trans _ (Coins.upper (k := u) (row_nd x) (degree_law h.bp x) (by have := h.bp; omega) he)
  rw [show 41*u=40*u+u by omega]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h.degree)

def cut (b m k : Nat) := 2*(2^k*m*(b*b))

theorem Regime.parameters (w : Regime n N b u m j q k) :
    0 < cut b m k ∧ q*q*cut b m k ≤ b*b*(4*u)*(4*u) := by
  have hm : 0 < m := by have := w.ml;have := w.log;have := w.degree;omega
  unfold cut
  refine ⟨Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos (by decide)) hm) (Nat.mul_pos w.bp w.bp)),?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w.mh))))
  have hh := Nat.mul_le_mul_left (4*4*(b*b)*u) w.mix
  rw [show 40 = 2*2*2*5 by decide]
  apply Nat.le_trans _ (Nat.le_trans hh (Nat.le_of_eq (by ac_rfl)))
  rw [show 4=2*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem spectral_tail (w : Regime n N b u m j q k) :
    Sample.count (samples n b) (fun f => ¬ Bound (centered b f) (cut b m k))*2^j ≤
      (samples n b).length*n*2 := by
  obtain ⟨i,hi⟩ := w.power
  have hm : j ≤ m := by have := w.degree;have := w.ml;omega
  have hn : n ≤ b*m := Nat.le_trans w.high (Nat.le_trans
    (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left b w.ml))
  have h := sharp_markov (H := cut b m k) w.bp hn (by have := w.log;omega) w.scale hi
  have ht : 0 < 2^k*m*(b*b) := by have := w.parameters.1; unfold cut at this; omega
  unfold cut at h
  rw [Nat.mul_pow 2 _ m,← Nat.mul_assoc] at h
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm))
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos ht)

def Event (b u m k : Nat) (f : State n) :=
  WalkMix.Regular f (4*u) (41*u) ∧ Bound (centered b f) (cut b m k)

theorem good (w : Regime n N b u m j q k) :
    Lottery.safe (samples n b) (Event b u m k) (N^6) := by
  let xs := samples n b
  let lo := fun f : State n => ∃ x, WalkMix.deg f x < 4*u
  let hi := fun f : State n => ∃ x, 41*u < WalkMix.deg f x
  let bad := fun f : State n => ¬ Bound (centered b f) (cut b m k)
  have h₁ : Sample.count xs lo*2^j ≤ xs.length*n :=
    Nat.le_trans (Rounding.union (ys := vs n) (fails := fun x f => WalkMix.deg f x < 4*u)
      (fun _ _ ⟨x,hx⟩ => ⟨x,mem _,hx⟩) (fun x _ => small w x)) (by rw [LocalGraph.size,Nat.mul_comm];exact Nat.le_refl _)
  have h₂ : Sample.count xs hi*2^j ≤ xs.length*n :=
    Nat.le_trans (Rounding.union (ys := vs n) (fails := fun x f => 41*u < WalkMix.deg f x)
      (fun _ _ ⟨x,hx⟩ => ⟨x,mem _,hx⟩) (fun x _ => big w x)) (by rw [LocalGraph.size,Nat.mul_comm];exact Nat.le_refl _)
  have h₃ : Sample.count xs bad*2^j ≤ xs.length*(n*2) := by rw [← Nat.mul_assoc];exact spectral_tail w
  have hp : 0 < n := by have := w.low;omega
  have he : N^6*(n+n+n*2) ≤ 2^j := by
    have hh := Nat.mul_le_mul_right n (show 2 ≤ n by
      have h := Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 w.bp) (show 1 ≤ u by have := w.log;have := w.degree;omega)) (Nat.le_of_lt w.low)
      omega)
    have hn := w.order
    have hl := Nat.mul_le_mul hn hn
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (mass_bound w.log)
  refine ⟨by rw [samples,Coins.size w.bp];exact Nat.pow_pos w.bp,?_⟩
  apply Nat.le_of_mul_le_mul_right (c := n+n+n*2) _ (by omega)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  rw [Nat.mul_add,Nat.mul_add]
  apply Nat.le_trans _ (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)
  rw [← Nat.add_mul,← Nat.add_mul]
  apply Nat.mul_le_mul_right
  unfold Sample.count
  rw [← mplus,← mplus]
  apply mono
  intro f _
  by_cases hl : lo f
  · simp [hl,bit];split <;> omega
  by_cases hh : hi f
  · simp [hh,bit];split <;> omega
  by_cases hb : bad f
  · simp [hb,bit];split <;> omega
  have ok : Event b u m k f := ⟨⟨by have := w.log;have := w.degree;omega,
     fun x => Nat.le_of_not_gt fun h => hl ⟨x,h⟩,
     fun x => Nat.le_of_not_gt fun h => hh ⟨x,h⟩,by omega⟩,Classical.byContradiction hb⟩
  simp [ok]
theorem law (w : Regime n N b u m j q k) (lo : 41*u ≤ W) (hi : W ≤ 64*u) :
    Lottery.safe (samples n b) (fun f => ∃ B, WalkMix.Regular f (4*u) W ∧
      WalkMix.Scale f B ∧ WalkMix.Contracts f B q) (N^6) := by
  apply lift (good w)
  rintro f ⟨r,h⟩
  obtain ⟨B,s⟩ := WalkMix.scale_exists r
  exact ⟨B,⟨r.pos,r.low,fun x => Nat.le_trans (r.high x) lo,by omega⟩,s,
    contracts (by have := w.low;omega) r s h w.parameters.1 w.parameters.2⟩

theorem lemma_B_1 (w : Regime n N b u m j q k) (lo : 41*u ≤ W) (hi : W ≤ 64*u)
    (ht : 2*n^4 ≤ q^t) :
    Lottery.safe (samples n b) (fun f =>
      (∀ x, 4*u ≤ load id (graph f) x ∧ load id (graph f) x ≤ W) ∧
      WalkMix.RoutesAll f W t 32) (N^6) := by
  apply lift (law w lo hi)
  rintro f ⟨_,r,s,c⟩
  exact ⟨fun x => by rw [valence]; exact ⟨r.low _,r.high _⟩,
    WalkMix.multi (by have := w.low;omega) r s c ht⟩

theorem certificates (w : Regime n N b u m j q k) (lo : 41*u ≤ W) (hi : W ≤ 64*u)
    (ht : 2*n^4 ≤ q^t) :
    Lottery.safe (samples n b) (WalkMix.Certificate W t 32) (N^6) := by
  apply lift (law w lo hi)
  rintro f ⟨B,r,s,c⟩
  exact ⟨_,B,r,s,WalkMix.many (WalkMix.reach_all r s c ht)⟩
end Sharp
