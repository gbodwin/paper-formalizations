import Cost.Contest
namespace Directed.Serial
open Maker Adaptive Difference Finset Ties Online Witness
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ} {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ}
    (past : List (Finset V))

def run (K : ℕ) :
    ℕ → Log V → Finset (Pair V) → Finset V → Family V → ℚ → Runner (Finset V)
  | 0,_,_,U,_,_ => done U
  | n+1,h,P,U,w,B =>
    if live : P.Nonempty then
      let v := native G past h K P U w B
      let e := v.1
      tick v.2 (Online.chain (Serial.sampler (pick P live)) fun j =>
        let f := Program.metric G (e.1 j.val) j.val.1
        Online.chain (Serial.sampler (level K (e.1 j.val) f)) fun t =>
          let Y := hit U (e.1 j.val) f t
          run K n ((j.val,Y)::h) (P.erase j.val) (U \ Y) e.1 e.2)
    else done U

def rate (n : ℕ) := 2*n^2+3

theorem run_spec (hk : 0 < K) (kn : K ≤ Fintype.card V) (s : Ready G K P U w B)
    (r : ℕ) (h : Log V) :
    let n := Fintype.card V
    Refines (rate n) (r*stageFee n) (run G past K r h P U w B)
      (follow G (Difference.policy G) past (logarithmic n) r h P U w B) := by
  intro n
  induction r generalizing h P U w B with
  | zero => exact finish U _ _
  | succ r ih =>
    rw [run,follow,Nat.succ_mul,add_comm (r*stageFee n)]
    by_cases live : P.Nonempty
    · have he := native_spec G past h s hk kn
      rw [dite_eq_left live,dite_eq_left live]
      dsimp only
      rw [he.1]
      apply Refines.charge _ he.2
      apply sampled (pick_spec P live)
      intro j
      obtain ⟨v,g,q⟩ := Serial.next G past h s (logarithmic n)
      have nn := v.valid.nn j
      have bound : K ≤ n^2 := kn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      have l := level_spec (G:=G) (i:=j.val.1) hk bound
        (fun i => (Rat.cast_nonneg (K:=ℝ)).mp (nn i)) (g j.val j.property)
      apply sampled l
      intro t
      apply ih (q j.val j.property _ (sdiff_subset ..))
    rw [dite_eq_right live,dite_eq_right live]
    exact finish U _ _

def trial (K : ℕ) :=
  let P := initial G K
  run G past K P.card [] P univ (fun _ _ => 1/K) (1/K)

theorem trial_spec (hk : 0 < K) (kn : K ≤ Fintype.card V) :
    let n := Fintype.card V
    Refines (rate n) (n^2*stageFee n) (trial G past K)
      (Ties.once G (Difference.policy G) past K) := by
  have h := run_spec G past hk kn (Serial.start G hk) (initial G K).card []
  exact ⟨h.eq,h.suffix,fun t => (h.money t).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Fair.card_bound _)) _)⟩
end Directed.Serial
