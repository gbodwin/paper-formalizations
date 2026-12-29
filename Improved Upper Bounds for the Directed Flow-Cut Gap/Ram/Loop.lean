import Ram.Draw
namespace Directed.Ram
open Maker Adaptive Difference Finset Ties Online Witness Serial
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ} {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ}
    (past : List (Finset V))

theorem spend {X : Type} {u z : Runner X} {v k a b : ℕ}
    (h : Refines v k u z) (e : a ≤ b) :
    Refines v (b+k) (tick a u) z := by
  have r := h.charge e 0
  exact ⟨r.eq,r.suffix,r.money⟩

def stepFee (n : ℕ) := contestFee n+loopFee n+drawFee n
def play (K : ℕ) :
    ℕ → Log V → Finset (Pair V) → Finset V → Family V → ℚ → Runner (Finset V)
  | 0,_,_,U,_,_ => done U
  | n+1,h,P,U,w,B =>
    if live : P.Nonempty then
      let v := dispatch G past h K P U w B
      let e := v.1
      tick (v.2+loopFee (Fintype.card V)) (Online.chain (Serial.sampler (pick P live)) fun j =>
        let d := makeDraw G K (e.1 j.val) j.val.1
        tick d.2 (Online.chain (Serial.sampler d.1.2) fun t =>
          let Y := (mark U (e.1 j.val) d.1.1 t).1.toFinset
          play K n ((j.val,Y)::h) (P.erase j.val) (U \ Y) e.1 e.2))
    else done U

theorem play_spec (hk : 0 < K) (kn : K ≤ Fintype.card V) (s : Ready G K P U w B)
    (r : ℕ) (h : Log V) :
    let n := Fintype.card V
    Refines (rate n) (r*stepFee n) (play G past K r h P U w B)
      (follow G (Difference.policy G) past (logarithmic n) r h P U w B) := by
  intro n
  induction r generalizing h P U w B with
  | zero => exact finish U _ _
  | succ r ih =>
    rw [play,follow,Nat.succ_mul,add_comm (r*stepFee n)]
    by_cases live : P.Nonempty
    · have he := dispatch_spec G past h s hk kn
      rw [dite_eq_left live,dite_eq_left live]
      dsimp only
      rw [he.1,show stepFee n + r*stepFee n =
        contestFee n+loopFee n+(drawFee n+r*stepFee n) from Nat.add_assoc ..]
      apply Refines.charge _ (Nat.add_le_add_right he.2 _)
      apply sampled (pick_spec P live)
      intro j
      obtain ⟨v,g,q⟩ := Serial.next G past h s (logarithmic n)
      have nn := v.valid.nn j
      have bound : K ≤ n^2 := kn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      have l := level_spec (G:=G) (i:=j.val.1) hk bound
        (fun i => (Rat.cast_nonneg (K:=ℝ)).mp (nn i)) (g j.val j.property)
      obtain ⟨x,y⟩ := draw_spec G hk kn
        (fun i => (Rat.cast_nonneg (K:=ℝ)).mp (nn i)) (g j.val j.property) j.val.1
      rw [x]
      apply spend _ y
      apply sampled l
      intro t
      dsimp only
      rw [(mark_spec ..).1]
      apply ih (q j.val j.property _ (sdiff_subset ..))
    rw [dite_eq_right live,dite_eq_right live]
    exact finish U _ _

def startFee (n : ℕ) := initFee n+(35+n*14+n^2*(26+8*n))
def attempt (K : ℕ) :=
  let p := beginPairs G K
  let P := p.1.toFinset
  let n := Fintype.card V
  tick (p.2+(35+n*14+n^2*(26+8*n))) (play G past K P.card [] P univ (fun _ _ => 1/K) (1/K))

def trialFee (n : ℕ) := startFee n+n^2*stepFee n
theorem attempt_spec (hk : 0 < K) (kn : K ≤ Fintype.card V) :
    let n := Fintype.card V
    Refines (rate n) (trialFee n) (attempt G past K)
      (Ties.once G (Difference.policy G) past K) := by
  have h := play_spec G past hk kn (Serial.start G hk) (Maker.initial G K).card []
  dsimp only [attempt,trialFee,startFee]
  rw [(init_spec G hk).1]
  apply spend _ (Nat.add_le_add_right (init_spec G hk).2 _)
  exact ⟨h.eq,h.suffix,fun t => (h.money t).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Fair.card_bound _)) _)⟩
end Directed.Ram
