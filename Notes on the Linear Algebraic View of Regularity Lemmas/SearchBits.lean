import Height
import Estimator
namespace Heights
open Sketch Notes Finset Certified
variable {m n b k : ℕ} {A B : Q m n}

def width (x : ℚ) := max x.num.natAbs.log2 x.den.log2 + 1

def inputBits (A : Q m n) (e : ℚ) :=
  max (width e) (univ.sup fun i => univ.sup fun j => width (A i j))

theorem width_spec (x : ℚ) : Small (width x) x := by
  exact ⟨Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.succ_le_succ (le_max_left _ _))),
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.succ_le_succ (le_max_right _ _)))⟩

theorem input_spec (A : Q m n) (e : ℚ) :
    Small (inputBits A e) e ∧ Bounded (inputBits A e) A := by
  refine ⟨(width_spec _).up (le_max_left _ _), fun i j => (width_spec _).up ?_⟩
  unfold inputBits
  apply le_trans _ (le_max_right _ _)
  exact (le_sup (f := fun j => width (A i j)) (mem_univ j)).trans
    (le_sup (f := fun i => univ.sup fun j => width (A i j)) (mem_univ i))

theorem rectangle {D : Q m n} (hd : D ∈ rects m n) : Bounded b D := by
  obtain ⟨S,T,rfl⟩ := mem_rects.mp hd
  intro i j
  simp only [qbox,Matrix.of_apply]
  split
  · exact small_one _
  · exact small_zero _

theorem candidate (ha : Bounded b A) {L : List (Q m n)} (hl : L ∈ tuples m n k) :
    Bounded (fitBits m n k b) (fit A k L) :=
  fit_bound ha k L (fun D hd => rectangle ((mem_tuples.mp hl).2 D hd))

theorem winner (ha : Bounded b A) (k : ℕ) :
    Bounded (fitBits m n k b) (oracle A k).1 := by
  unfold oracle
  rcases (scan_spec A k (tuples m n k) 0 0).2.1 with h | ⟨L,hl,h⟩
  · rw [h]; exact bound_zero _
  · rw [h]; exact candidate ha hl

theorem score (ha : Bounded b A) (k : ℕ) :
    Small (innerBits m n (fitBits m n k b)) (dot (oracle A k).1 (oracle A k).1) :=
  inner (winner ha k) (winner ha k)

theorem threshold (ha : Bounded b A) {e : ℚ} (he : Small b e) :
    Small (b+b+innerBits m n b) (e^2 * dot A A) := by
  rw [sq]
  exact (he.mul he).mul (inner ha ha)

def nextBits (m n k b : ℕ) := b + fitBits m n k (b+b+1) + 1
def loopBits (m n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,b => b
  | fuel+1,i,b => loopBits m n f fuel (i+1) (nextBits m n (f (steps f i)) b)

theorem loopBits_ge (m n : ℕ) (f : ℕ → ℕ) (fuel i b : ℕ) :
    b ≤ loopBits m n f fuel i b := by
  induction fuel generalizing i b with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [loopBits]
    exact le_trans (by unfold nextBits; omega) (ih (i+1) _)

theorem loop_bound (ha : Bounded b A) (hb : Bounded b B) (e : ℚ)
    (f : ℕ → ℕ) (fuel i : ℕ) :
    Bounded (loopBits m n f fuel i b) (loop A e f fuel i B).sketch := by
  induction fuel generalizing i b B with
  | zero => exact hb
  | succ fuel ih =>
    rw [loop]
    split
    · exact hb.up (loopBits_ge _ _ _ _ _ _)
    · rw [loopBits]
      exact ih (ha.up (by omega))
        (hb.add (winner (ha.sub hb) _)) (i+1)

def solveBits (A : Q m n) (e : ℚ) (f : ℕ → ℕ) :=
  loopBits m n f (⌊1/e^2⌋₊ + 1) 0 (inputBits A e)

theorem solve_bound (A : Q m n) (e : ℚ) (f : ℕ → ℕ) :
    Bounded (solveBits A e f) (solve A e f).sketch :=
  loop_bound (input_spec A e).2 (bound_zero _) e f _ _

theorem coefficient_bits (E : EdgeList n) (e : ℚ) (f : ℕ → ℕ) (p : Pair (V n)) :
    let x := coeff (traceSolve (matrix E) e f).1.sketch p
    let bits := solveBits (matrix E) e f + 1
    x.num.natAbs < 2^bits ∧ x.den < 2^bits := by
  rw [(trace_spec _ _ _).1]
  apply Small.bits
  unfold coeff
  split
  · exact solve_bound _ _ _ _ _
  · exact small_zero _
end Heights
