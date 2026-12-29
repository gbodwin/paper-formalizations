import AddrOuter
namespace GraphRegularity.Gate.Addr.Weak
open Machine Occ.Word
open Occ.Stack (encodePart cleanRound bound_eq)
variable {α : Type} {o : Port α} {n b U : ℕ} [NeZero n] {A : MatrixQ n} {q : OracleQ n} {δ : ℚ}
def ready (α : Type) (c : Occ.Config (Fin n) n) (w : ℕ) (m : Store) (k i : ℕ) : Outer α :=
  let r := Occ.run c i
  .ready k (decide (i=0)) n m (encodePart r.current) (encodePart r.best) (record w r.score)

def roundTime (n b U : ℕ) :=
  let w := width n b
  copyTime n w + askTime n b U + (Change.time n w+1+1)

theorem adaptive (ho : Interface o q b U) (h : WL.Sized b A) (hp : Cost.Bits b (δ:ℝ))
    (k i : ℕ) :
    let c := RR.config q U false A δ
    let w := width n b
    let m := memory w (weighted A δ)
    Within (advance o) (roundTime n b U) (ready α c w m (k+1) i) (ready α c w m k (i+1)) := by
  intro c w m
  let r := Occ.run c i
  let p := Occ.tick c r.current
  let f := decide (i=0)
  let a := encodePart r.current
  let best := encodePart r.best
  let old := record w r.score
  have u := copies o k n w f m a best old (memLen w _) (Feed.small _)
  have v := (ask ho h hp r.current).lift (g := advance o) (.query k f m a best old)
    (by intro x y z; simp only [advance,z])
  have t := cleanRound c rfl r.current
  rw [bound_eq] at t
  have hs : Fits w (rep r.score) :=
    fits_bits ((scoreBound q U false h hp i).mono (roomScore n b))
  have ht : Fits w (rep p.score) :=
    fits_bits ((nextBits q U false r.current h hp).mono (roomScore n b))
  have z := (Change.transition n w f a best _ _ _ _ (Feed.small _) (Feed.small _) hs ht t).lift
    (g := advance o) (.decideBest k f n m) (by intro x y j; simp only [advance,j])
  let flag := f || !decide (r.score ≤ p.score)
  have eq : ready α c w m k (i+1) = Outer.ready k false n m (encodePart p.next)
      (if flag then a else best) (if flag then record w p.score else old) := by
    have iff : flag = true ↔ i=0 ∨ p.score < r.score := by simp [flag,f,not_le]
    rw [ready,Occ.run]
    dsimp only
    simp only [Nat.succ_ne_zero,decide_false,iff]
    unfold p r
    split <;> rfl
  rw [eq]
  exact (u.trans v).trans (.cons rfl (z.trans (.one rfl)))

theorem rounds (ho : Interface o q b U) (h : WL.Sized b A) (hp : Cost.Bits b (δ:ℝ))
    (k i : ℕ) :
    let c := RR.config q U false A δ
    let w := width n b
    let m := memory w (weighted A δ)
    Within (advance o) (k*roundTime n b U) (ready α c w m k i) (ready α c w m 0 (i+k)) := by
  intro c w m
  induction k generalizing i with
  | zero => rw [zero_mul]; exact .exactT (.refl _)
  | succ k ih =>
    rw [Nat.succ_mul,add_comm (k*_),show i+(k+1) = i+1+k by omega]
    exact (adaptive ho h hp k i).trans (ih _)
end GraphRegularity.Gate.Addr.Weak
