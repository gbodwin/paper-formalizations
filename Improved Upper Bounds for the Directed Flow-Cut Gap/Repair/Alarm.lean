import Repair.Tail
noncomputable section
namespace Directed.Pace
open Finset Adaptive Fair Ties Maker
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {P : Finset (Pair V)} {U : Finset V} {w : Family V}
  {B : ℚ} {k t : ℕ}

def loud (P : Finset (Pair V)) (d : Weights V) (k t : ℕ) :=
  univ.filter fun p => 2*(t:ℝ)*P.card < k*Q P d p

def alarm (G : V → V → Prop) (P : Finset (Pair V)) (d : Weights V) (k t : ℕ)
    (Z : Finset V) : ℝ :=
  if ∃ p ∈ loud P d k t, Live G Z p.1 p.2 then 1 else 0

omit [DecidableRel G] [LinearOrder V] in
theorem alarm_bound (d : Weights V) (Z : Finset V) :
    alarm G P d k t Z ≤ ∑ p ∈ loud P d k t, alive G p.1 p.2 Z := by
  have nn (p : Pair V) (_ : p ∈ loud P d k t) : 0 ≤ alive G p.1 p.2 Z := by
    unfold alive; split <;> norm_num
  unfold alarm
  split
  next h =>
    obtain ⟨p,hp,l⟩ := h
    exact le_trans (by simp [alive,l]) (single_le_sum nn hp)
  exact sum_nonneg nn

theorem fixed (v : OK G P U (real w) B) (keep : Continue V) (log : Log V)
    (live : P.Nonempty) (hk : k ≤ P.card) (t : ℕ) :
    let c := prefixCode G w keep k log P U
    let g := alarm G P (dist G (real w)) k t
    c.val g ≤ (Fintype.card V:ℝ)^2 / 2^t ∧
    ∀ b, c.seen b g ≤ (Fintype.card V:ℝ)^2 / 2^t := by
  intro c g
  have pos : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr live)
  obtain ⟨x,_⟩ := live
  have ok := (joint G log keep x.1 x.2 v k).1
  suffices top : c.val g ≤ (Fintype.card V:ℝ)^2 / 2^t from
    ⟨top,fun b => (Code.bracket ok b (f:=g)
      (fun _ => by unfold g alarm; split <;> norm_num)).1.trans top⟩
  let S := loud P (dist G (real w)) k t
  apply (sum_majorant c ok g S (fun p => alive G p.1 p.2) (alarm_bound _)).trans
  have one (p : Pair V) (hp : p ∈ S) : c.val (alive G p.1 p.2) ≤ 1/2^t := by
    have q := ratio v p
    apply (survival G log v keep p.1 p.2 hk).1.trans
    apply blocks (div_nonneg q.1 pos.le) ((div_le_one pos).mpr q.2)
    rw [← mul_div_assoc,lt_div_iff₀ pos]
    exact (mem_filter.mp hp).2
  apply (sum_le_sum one).trans
  have m : (S.card:ℝ) ≤ (Fintype.card V:ℝ)^2 := by
    exact_mod_cast (card_le_univ S).trans_eq (by simp [Pair,pow_two])
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  gcongr
end Directed.Pace
