import PivotSize
import TrialSize
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Cost
open Learn Algorithmic Algorithmic.Quad
variable {V : Type} [Fintype V] {M : Mat V} {u : V → ℝ} {b c d : ℕ}

def bilinear (n b c d : ℕ) := n*(c+(d+d+(d+d)+1)+1) + n*n*(b+d+d+1)+1
def polar (n b c d : ℕ) := bilinear n b c d + bilinear n b c d + 1

theorem pairSize (hm : ∀ p, Bits b (M p)) (hu : ∀ i, Bits c (u i))
    {x y : X V} (hx : ∀ i, Bits d (x i)) (hy : ∀ i, Bits d (y i)) :
    Bits (bilinear (Fintype.card V) b c d) (pair M u x y) := by
  have left := Bits.sum fun i =>
    (hu i).mul (((hx (true,i)).mul (hy (true,i))).add ((hx (false,i)).mul (hy (false,i))))
  have right := Bits.sum fun p => ((hm p).mul (hx (true,p.1))).mul (hy (false,p.2))
  rw [Fintype.card_prod] at right
  exact left.sub right

theorem polarSize (hm : ∀ p, Bits b (M p)) (hu : ∀ i, Bits c (u i))
    {x y : X V} (hx : ∀ i, Bits d (x i)) (hy : ∀ i, Bits d (y i)) :
    Bits (polar (Fintype.card V) b c d) ((form M u).B x y) :=
  (pairSize hm hu hx hy).add (pairSize hm hu hy hx)

def outSize (n b c d : ℕ) := d + (bilinear n b c d + 0 + 1 + polar n b c d + d) + 1

theorem terminal (hm : ∀ p, Bits b (M p)) (hu : ∀ i, Bits c (u i))
    {t : ℕ} {l : List (X V)} {v : X V} (h : Safe (form M u) d t l)
    (g : (form M u).test t l = some v) (i : Bool × V) :
    Bits (outSize (Fintype.card V) b c d) (v i) := by
  induction t generalizing l with
  | zero => contradiction
  | succ t ih =>
    cases l with
    | nil => contradiction
    | cons x l =>
      rw [Safe] at h
      have hx := h.1 x (by simp)
      rw [Pivot.Form.test] at g
      split at g
      · cases Option.some.inj g
        exact (hx i).mono (by unfold outSize; omega)
      split at g
      · rename_i hz
        cases e : l.find? (fun y => decide ((form M u).B x y ≠ 0)) with
        | none => rw [e] at g; exact ih (h.2.1 hz) g
        | some y =>
          rw [e] at g
          cases Option.some.inj g
          have hy := h.1 y (List.mem_cons_of_mem x (List.mem_of_find?_eq_some e))
          exact (hy i).add (((((pairSize hm hu hy hy).add (Bits.one (b := 0))).neg).div
            (polarSize hm hu hx hy)).mul (hx i))
      · exact ih (h.2.2 ‹_›) g

def stored (n b c : ℕ) := width (2*n) (polar n b c 0)

theorem active (hm : ∀ p, Bits b (M p)) (hu : ∀ i, Bits c (u i)) :
    Safe (form M u) (stored (Fintype.card V) b c)
      (Fintype.card (Bool × V)) (Pivot.Form.axes (Bool × V)) := by
  unfold stored
  rw [← show Fintype.card (Bool × V) = 2 * Fintype.card V by simp]
  apply axesSafe (fun _ _ => add_comm _ _)
  exact fun i j => polarSize hm hu (bitDelta i) (bitDelta j)

variable [Nonempty V]
def diagonal (n b j t : ℕ) := n*n*(b+1) + (j + playSize n t (4*n*j) + n + 1)
def witnessBits (n b j t : ℕ) :=
  let c := diagonal n b j t
  outSize n b c (stored n b c)

theorem checkSize (hm : ∀ p, Bits b (M p)) (Q : Mat V → Cut V) (j t : ℕ) :
    let P := |rect M (Q M)|
    let z := history M P j t
    let a := form M (scaled P j z)
    let n := Fintype.card V
    (∀ i, Bits (diagonal n b j t) (scaled P j z i)) ∧
    Safe a (stored n b (diagonal n b j t)) (Fintype.card (Bool × V)) (Pivot.Form.axes (Bool × V)) ∧
    ∀ v, check M P j z = some v → ∀ i, Bits (witnessBits n b j t) (v i) := by
  intro P z a n
  have hp : Bits (n*n*(b+1)) P := by
    rw [← show Fintype.card (V × V) = n*n by simp [n]]
    apply Bits.abs
    unfold rect
    apply Bits.sum
    intro p; split
    · exact hm p
    · exact Bits.zero
  have hu (i : V) : Bits (diagonal n b j t) (scaled P j z i) := by
    have un : Bits n (unif V i) :=
      ((Bits.one (b := 0)).div (Bits.nat (le_refl n))).mono (by omega)
    exact hp.mul (((Bits.nat (le_refl j)).mul (plays (inner M P j) t i)).add un)
  have h := active hm hu
  exact ⟨hu,h,fun _ g => terminal hm hu h g⟩

end GraphRegularity.Cost
