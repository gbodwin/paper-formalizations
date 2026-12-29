import AlignTable
namespace DynamicSpanners.Align
open Regroup Regroup.Link Restore Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Count scanned incidences including repeats, and old/new postings per directed key. -/
def posts (K : ℕ) (w : Bank V) (S : Finset V) (D : Graph V) :=
  ∑ e ∈ D, (post K w S e).card

def bill3 (K : ℕ) (w : Bank V) (S : Finset V) (e : V × V) :=
  let z := edit K w e
  let J := focus z.2
  let D := dirty K w e
  12 + z.2.length + J.card + visits K w J + visits K z.1 J + D.card +
    posts K w S D + posts K z.1 S D

theorem charged3 {K : ℕ} (kp : 0<K) {w : Bank V} (ok : w.ok) (S : Finset V) (e : V × V) :
    bill3 K w S e ≤ 654*K := by
  let z := edit K w e
  let J := focus z.2
  let D := dirty K w e
  have a := edit_ok kp ok e
  have l : z.2.length ≤ 7 := a.2.2.1
  have f : J.card ≤ 14 := (focus_size z.2).trans (Nat.mul_le_mul_left _ l)
  have b (v : Bank V) : visits K v J ≤ 28*K := by
    apply le_trans (b:=∑ _p ∈ J, 2*K)
    · apply sum_le_sum
      intro p _
      rw [Nat.two_mul]
      exact (card_union_le ..).trans (Nat.add_le_add (bounded kp ..) (bounded kp ..))
    · rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      exact (Nat.mul_le_mul_right _ f).trans (le_of_eq (by ring))
  have c {v : Bank V} (h : v.ok) : posts K v S D ≤ D.card*2 := by
    apply le_trans (b:=∑ _p ∈ D, 2)
    · exact sum_le_sum (fun p _ => (post_ok K h S p).1)
    · rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  have dl : D.card ≤ 112*K+1 := dirty_le kp ok e
  have one := b w
  have two := b z.1
  have left := c ok
  have right := c (v:=z.1) a.2.1
  change 12+z.2.length+J.card+visits K w J+visits K z.1 J+D.card+
    posts K w S D+posts K z.1 S D ≤ _
  omega

def front3 (K d D x : ℕ) (E : ℕ → V × V) (xs : List V) (i : ℕ) : Graph V :=
  if K ≤ d then ∅ else
    let t := threshold K d D
    reply K t E (seed x xs t) i

def work3 (K d D x : ℕ) (E : ℕ → V × V) (xs : List V) (i : ℕ) :=
  if K ≤ d then 1 else
    let t := threshold K d D
    bill3 K (machine K t E i).store (seed x xs t) (E i)


theorem step {K d D T : ℕ} (kp : 0<K) {E : ℕ → V × V} (g : Legal D T E)
    (x : ℕ) (xs : List V) (i : ℕ) (l : i<T) :
    Single (tail K d D E (i+1)) ∧ Sub (tail K d D E (i+1)) (graph E (i+1)) ∧
    Degree (tail K d D E (i+1)) (D*d/K) ∧ edits (tail K d D E i) (tail K d D E (i+1)) ≤ 3 ∧
    work3 K d D x E xs i ≤ 654*K := by
  obtain ⟨a,b,c,h,_⟩ := upkeep (d:=d) kp g x xs i l
  refine ⟨a,b,c,h,?_⟩
  unfold work3
  split
  · omega
  · exact charged3 kp (store_ok kp _ E i).1 _ _
end DynamicSpanners.Align
