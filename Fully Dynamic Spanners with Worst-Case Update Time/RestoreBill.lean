import RestoreRun
namespace DynamicSpanners.Restore
open Regroup Regroup.Link Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Count scanned incidences including repeats, and old/new postings per directed key. -/
def catalog (K : ℕ) (w : Bank V) (S : Finset V) (D : Graph V) :=
  ∑ e ∈ D, (records K w S e).card

def visits (K : ℕ) (w : Bank V) (J : Finset (V × ℕ)) :=
  ∑ p ∈ J, (pane K w p.1 p.2).card

def bill (K : ℕ) (w : Bank V) (S : Finset V) (e : V × V) :=
  let z := edit K w e
  let J := focus z.2
  let D := dirty K w e
  12 + z.2.length + J.card + visits K w J + visits K z.1 J + D.card +
    catalog K w S D + catalog K z.1 S D

theorem charged {K : ℕ} (kp : 0<K) {w : Bank V} (ok : w.ok) (S : Finset V) (e : V × V) :
    bill K w S e ≤ 1106*K := by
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
  have c {v : Bank V} (h : v.ok) : catalog K v S D ≤ D.card*4 := by
    apply le_trans (b:=∑ _p ∈ D, 4)
    · exact sum_le_sum (fun p _ => (records_ok K h S p).1)
    · rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  have dl : D.card ≤ 112*K+1 := dirty_le kp ok e
  have one := b w
  have two := b z.1
  have left := c ok
  have right := c (v:=z.1) a.2.1
  change 12+z.2.length+J.card+visits K w J+visits K z.1 J+D.card+
    catalog K w S D+catalog K z.1 S D ≤ _
  omega

def threshold (K d D : ℕ) := min d (D*d/K)
def tail (K d D : ℕ) (E : ℕ → V × V) (i : ℕ) :=
  if K ≤ d then graph E i else (machine K (threshold K d D) E i).paid
def front (K d D x : ℕ) (E : ℕ → V × V) (xs : List V) (i : ℕ) : Graph V :=
  if K ≤ d then ∅ else
    let t := threshold K d D
    answer K t E (seed x xs t) i

def work (K d D x : ℕ) (E : ℕ → V × V) (xs : List V) (i : ℕ) :=
  if K ≤ d then 1 else
    let t := threshold K d D
    bill K (machine K t E i).store (seed x xs t) (E i)

def Legal (D T : ℕ) (E : ℕ → V × V) :=
  ∀ i ≤ T, Single (graph E i) ∧ Degree (graph E i) D

theorem upkeep {K d D T : ℕ} (kp : 0<K) {E : ℕ → V × V} (h : Legal D T E)
    (x : ℕ) (xs : List V) (i : ℕ) (l : i<T) :
    Single (tail K d D E (i+1)) ∧ Sub (tail K d D E (i+1)) (graph E (i+1)) ∧
    Degree (tail K d D E (i+1)) (D*d/K) ∧ edits (tail K d D E i) (tail K d D E (i+1)) ≤ 3 ∧
    work K d D x E xs i ≤ 1106*K := by
  unfold tail work
  split
  next yes =>
    have a : D ≤ D*d/K := (Nat.le_div_iff_mul_le kp).mpr (Nat.mul_le_mul_left D yes)
    refine ⟨(h _ l).1,fun _ _ m => m,fun u => ((h _ l).2 u).trans a,?_,by omega⟩
    rw [graph]
    generalize graph E i = G
    unfold Link.flip
    split
    · have s : G \ G.erase (E i) ⊆ {E i} := by intro e m;simp only [mem_sdiff,mem_erase] at m;grind
      rw [edits,sdiff_eq_empty_iff_subset.mpr (erase_subset ..),card_empty,Nat.add_zero]
      exact (card_le_card s).trans (by simp)
    · have s : insert (E i) G \ G ⊆ {E i} := by intro e m;simp only [mem_sdiff,mem_insert] at m;grind
      rw [edits,sdiff_eq_empty_iff_subset.mpr (subset_insert ..),card_empty,Nat.zero_add]
      exact (card_le_card s).trans (by simp)
  next no =>
    let t := threshold K d D
    have m := paid_ok kp t E i (fun j b => (h j (by omega)).1)
    have r := settle_ok m (E i) (h _ l).1
    rw [machine,advance,(store_ok kp t E i).2,graph]
    exact ⟨r.1.1.1,r.1.1.2.1,fun u => (r.1.1.2.2 u).trans (min_le_right ..),r.2,
      charged kp (store_ok kp t E i).1 _ _⟩
end DynamicSpanners.Restore
