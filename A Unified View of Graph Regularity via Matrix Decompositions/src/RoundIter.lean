import RoundFeed
namespace GraphRegularity.Gate.Feed
open Occ Occ.Stack Machine Occ.Word
variable {n : ℕ} [NeZero n] (c : Config (Fin n) n) (w : ℕ)
def packet (i : ℕ) :=
  let P := (Occ.run c i).current
  frame (record w (Occ.tick c P).score) (extra c P)

def stream : ℕ → ℕ → Stream
  | _,0 => []
  | i,k+1 => packet c w i ++ stream (i+1) k

def current (i : ℕ) (s : Stream) :=
  let r := Occ.run c i
  State.ready (decide (i=0)) (encodePart r.current) (encodePart r.best) (record w r.score) s

def perStep (n w : ℕ) := w+1+(maxTags n*(n+1)+1)+1+(Change.time n w + 1)
omit [NeZero n] in
theorem small (P : Occ.Part (Fin n)) : (encodePart P).length ≤ Change.size n := by
  rw [initLength,Change.size]
  exact Nat.mul_le_mul_right _ (by simpa using P.size)

theorem spend (P : Occ.Part (Fin n)) : (extra c P).length ≤ maxTags n*(n+1) := by
  rw [extra,Tr.packedLen,List.length_finRange]
  have a := fieldCap c P
  rw [fields,List.length_append] at a
  exact Nat.mul_le_mul_right _ (by omega)

theorem move (i : ℕ) (s : Stream) (he : c.e = Equiv.refl _)
    (hx : Fits w (rep (Occ.run c i).score))
    (hy : Fits w (rep (Occ.tick c (Occ.run c i).current).score)) :
    Within step (perStep n w) (current c w i (packet c w i ++ s)) (current c w (i+1) s) := by
  let r := Occ.run c i
  let p := Occ.tick c r.current
  have a := cleanRound c he r.current
  rw [bound_eq] at a
  have q := Change.transition n w (decide (i=0)) _ (encodePart r.best) _ _ r.score p.score
    (small _) (small _) hx hy a
  let k := decide (i=0) || !decide (r.score ≤ p.score)
  have h := one (decide (i=0)) (encodePart r.current) (encodePart r.best) (record w r.score) s
    (record w p.score) (if k then record w p.score else record w r.score) (extra c r.current)
    (encodePart p.next) (if k then encodePart r.current else encodePart r.best) _ q
  have cap : (record w p.score).length+((extra c r.current).length+1)+1+
      (Change.time n w+1) ≤ perStep n w := by
    rw [Minimum.recLen,perStep]
    have t := spend c r.current
    omega
  have eq : current c w (i+1) s =
      State.ready false (encodePart p.next) (if k then encodePart r.current else encodePart r.best)
      (if k then record w p.score else record w r.score) s := by
    have iff : k = true ↔ i=0 ∨ p.score < r.score := by simp [k,not_le]
    rw [current,Occ.run]
    dsimp only
    simp only [Nat.succ_ne_zero,decide_false,iff]
    unfold p r
    split <;> rfl
  rw [eq]
  exact h.mono cap
end GraphRegularity.Gate.Feed
