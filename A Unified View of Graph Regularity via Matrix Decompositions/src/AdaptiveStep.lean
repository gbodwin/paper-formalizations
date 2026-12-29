import AdaptiveHandoff
namespace GraphRegularity.Gate.Blocks.Loop
open Machine Occ.Word Addr
open Addr.Weak (Port Interface width roomScore)
open Occ.Stack (encodePart cleanRound bound_eq)
variable {α : Type} {o : Port α} {n b U : ℕ} [NeZero n] {A : MatrixQ n} {q : OracleQ n} {δ : ℚ}
def ready (α : Type) (c : Occ.Config (Fin n) n) (w : ℕ) (m : Store) (k i : ℕ) : State α :=
  let r := Occ.run c i
  .ready k (decide (i=0)) n m (encodePart r.current) (encodePart r.best) (record w r.score)

def roundTime (n b U : ℕ) :=
  let w := Weak.width n b
  handTime n b n U + (Change.time n w+1)

theorem adaptive (ho : Interface o q b U) (h : WL.Sized b A) (hp : Cost.Bits b (δ:ℝ))
    (k i : ℕ) :
    let c := RR.config q U true A δ
    let w := Weak.width n b
    let m := memory w (weighted A δ)
    Within (step o) (roundTime n b U) (ready α c w m (k+1) i) (ready α c w m k (i+1)) := by
  intro c w m
  let r := Occ.run c i
  let p := Occ.tick c r.current
  let f := decide (i=0)
  let a := encodePart r.current
  let best := encodePart r.best
  let old := record w r.score
  have cap : r.current.k ≤ n := by simpa using r.current.size
  have u := (handoff ho h hp k f r.current best old).mono
    (show handTime n b r.current.k U ≤ handTime n b n U from
      Nat.succ_le_succ (Nat.add_le_add
        (Nat.add_le_add_left (Nat.succ_le_succ (durationMono n b U cap)) _)
        (Nat.succ_le_succ (drainMono n w cap))))
  have t := cleanRound c rfl r.current
  rw [bound_eq] at t
  have hs : Fits w (rep r.score) :=
    fits_bits ((scoreBound q U true h hp i).mono (roomScore n b))
  have ht : Fits w (rep p.score) :=
    fits_bits ((nextBits q U true r.current h hp).mono (roomScore n b))
  have z := (Change.transition n w f a best _ _ _ _ (Feed.small _) (Feed.small _) hs ht t).lift
    (g := step o) (.refine k f n m) (by intro x y j; simp only [step,j])
  let flag := f || !decide (r.score ≤ p.score)
  have eq : ready α c w m k (i+1) = State.ready k false n m (encodePart p.next)
      (if flag then a else best) (if flag then record w p.score else old) := by
    have iff : flag = true ↔ i=0 ∨ p.score < r.score := by simp [flag,f,not_le]
    rw [ready,Occ.run]
    dsimp only
    simp only [Nat.succ_ne_zero,decide_false,iff]
    unfold p r
    split <;> rfl
  rw [eq]
  exact u.trans (z.trans (.one rfl))

theorem rounds (ho : Interface o q b U) (h : WL.Sized b A) (hp : Cost.Bits b (δ:ℝ))
    (k i : ℕ) :
    let c := RR.config q U true A δ
    let w := Weak.width n b
    let m := memory w (weighted A δ)
    Within (step o) (k*roundTime n b U) (ready α c w m k i) (ready α c w m 0 (i+k)) := by
  intro c w m
  induction k generalizing i with
  | zero => rw [zero_mul]; exact .exactT (.refl _)
  | succ k ih =>
    rw [Nat.succ_mul,add_comm (k*_),show i+(k+1) = i+1+k by omega]
    exact (adaptive ho h hp k i).trans (ih _)
end GraphRegularity.Gate.Blocks.Loop
