import WordPivot
namespace GraphRegularity.Machine
open Cost Algorithmic.Quad
variable {n w b : ℕ} (M : MatrixQ n) (u : DistQ n)

def coords (w : ℕ) (x y : VecQ n) (z : Bool) :=
  ((order n).map fun i => (Expr.run w (adjust M u x y z i)).2).sum

theorem list_charge {α : Type} (l : List α) (f : α → ℕ) {a : ℕ}
    (h : ∀ i ∈ l, f i ≤ a) : (l.map f).sum ≤ l.length*a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) (h x (by simp))

theorem coords_le (x y : VecQ n) (z : Bool)
    (h : ∀ i, WordCorrect n w (adjust M u x y z i)) :
    coords M u w x y z ≤ 2*n*block n w := by
  have t := list_charge (order n) (fun i => (Expr.run w (adjust M u x y z i)).2)
    (a := block n w) (fun i _ => (h i).2.trans (Nat.le_add_right _ _))
  rwa [ord_len] at t

/-- Audit cost of the visited branch. Charge a full partner scan even
when it stops early. This trace is separate from the returned witness. -/
def audit (w : ℕ) : ℕ → List (VecQ n) → ℕ
  | 0,_ => 0
  | _+1,[] => 0
  | k+1,x::l =>
    let q := Expr.run w (equation M u x x)
    q.2 + 2 + if q.1.1 < 0 then 0 else
      if q.1.1 = 0 then
        (l.map fun y => (Expr.run w (sym M u x y)).2+1).sum +
          match partner M u w x l with
          | none => audit w k l
          | some y => coords M u w x y true
      else
        (l.map fun y => coords M u w x y false).sum +
          audit w k (l.map fun y => project M u x y false)

theorem audit_le {k : ℕ} {l : List (VecQ n)} (h : ready M u w k l)
    (hl : l.length ≤ 2*n) : audit M u w k l ≤ k*wordStage n w := by
  induction k generalizing l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons x l =>
      rw [ready] at h
      rw [List.length_cons] at hl
      have len : l.length ≤ 2*n := by omega
      have hi := (h.1 x (by simp)).1
      have t : (Expr.run w (equation M u x x)).2 + 2 ≤ block n w :=
        Nat.add_le_add_right hi.2 _
      have e : (Expr.run w (equation M u x x)).1.1 = 0 ↔ (equation M u x x).value = 0 := by
        rw [hi.1]; exact Rat.num_eq_zero
      have scan := list_charge l (fun y => (Expr.run w (sym M u x y)).2+1)
        (partner_eq M u (w := w) x l (fun y hy =>
          (h.1 y (List.mem_cons_of_mem _ hy)).2.1)).2
      have u1 := scan.trans (Nat.mul_le_mul_right _ len)
      have proj (y) (hy : y ∈ l) z := coords_le M u x y z
        ((h.1 y (List.mem_cons_of_mem _ hy)).2.2 z)
      have u2 := (list_charge l _ (fun y hy => proj y hy false)).trans (Nat.mul_le_mul_right _ len)
      rw [audit,Nat.succ_mul,wordStage,Nat.succ_mul (2*n)]
      split
      · omega
      split
      · rename_i he
        split
        · have g := ih (h.2.1 (e.mp he)) len
          unfold wordStage at g
          rw [Nat.succ_mul (2*n)] at g
          omega
        · rename_i y hy
          have g := proj y (List.mem_of_find?_eq_some hy) true
          omega
      · rename_i he
        have g := ih (h.2.2 (mt e.mpr he)) (by rw [List.length_map]; exact len)
        unfold wordStage at g
        rw [Nat.succ_mul (2*n)] at g
        omega

def binaryDecision (hm : ∀ p, Bits b (M p:ℝ)) (hu : ∀ i, Bits b (u i:ℝ)) :=
  (walkWords M u _ _ _ (explicit_order hm hu)).val

theorem binaryDecision_spec (hm : ∀ p, Bits b (M p:ℝ)) (hu : ∀ i, Bits b (u i:ℝ)) :
    let w := precision n (b+stored n b b)
    audit M u w (2*n) ((order n).map unitVec) ≤ 2*n*wordStage n w ∧
    match binaryDecision M u hm hu with
    | some x => (form (pack M) (pack u)).q (pack x) < 0
    | none => ∀ x, 0 ≤ (form (pack M) (pack u)).q x := by
  intro w
  refine ⟨audit_le M u (explicit_order hm hu) (by rw [List.length_map,ord_len]),?_⟩
  unfold binaryDecision
  rw [(walkWords M u _ _ _ (explicit_order hm hu)).property]
  exact (decision M u).2

end GraphRegularity.Machine
