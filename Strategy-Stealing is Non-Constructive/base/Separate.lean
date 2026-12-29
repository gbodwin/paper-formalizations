import Crossing
namespace Steal.Hex.Parity
variable {n : Nat}

abbrev row (i : Cell n) := i.1.val
abbrev col (i : Cell n) := i.2.val

def hit (x y i : Cell n) := decide
  ((row x < row i ∧ row i ≤ row y ∧ col y < col i) ∨
   (row y < row i ∧ row i ≤ row x ∧ col x < col i))
def cap (x i j : Cell n) := decide
  ((row i < row j ∧ row x = row i ∧ col x < col i) ∨
   (row j < row i ∧ row x = row j ∧ col x < col j))
def initial (x i : Cell n) := decide (row i = 0 ∧ col x < col i)
def side (x i : Cell n) := decide (row i ≤ row x)
theorem xort (a b : Bool) : (a ^^ b) = true ↔
    (a = true ∧ ¬ b = true) ∨ (b = true ∧ ¬ a = true) := by
  cases a <;> cases b <;> decide

theorem horizontal (x y i j : Cell n) (e : edge x y) (f : edge i j)
    (a : x ≠ i) (b : x ≠ j) (c : y ≠ i) (d : y ≠ j) (g : row i = row j) :
    (hit x y i ^^ hit x y j) = (cap x i j ^^ cap y i j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [xort,hit,cap,decide_eq_true_eq,row,col] 
  simp [edge,Prod.ext_iff,Fin.ext_iff,row] at *
  grind (splits := 25)

theorem descending (x y i j : Cell n) (e : edge x y) (f : edge i j)
    (a : x ≠ i) (b : x ≠ j) (c : y ≠ i) (d : y ≠ j) (g : row i < row j) :
    (hit x y i ^^ hit x y j) = (cap x i j ^^ cap y i j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [xort,hit,cap,decide_eq_true_eq,row,col]
  simp [edge,Prod.ext_iff,Fin.ext_iff,row] at *
  grind (splits := 25)

theorem base (x i j : Cell n) (s : start true x) (a : x ≠ i) (b : x ≠ j)
    (f : edge i j) : (initial x i ^^ initial x j) = cap x i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [xort,initial,cap,decide_eq_true_eq,row,col]
  simp [start,coord,edge,Prod.ext_iff,Fin.ext_iff] at *
  grind (splits := 25)

theorem right (x y i : Cell n) (e : edge x y) (a : x ≠ i) (b : y ≠ i) (h : finish false i) :
    (side x i ^^ hit x y i) = side y i := by
  apply Bool.eq_iff_iff.mpr
  simp only [xort,hit,side,decide_eq_true_eq,row,col]
  simp [edge,finish,coord,Prod.ext_iff,Fin.ext_iff] at *
  grind (splits := 25)
end Steal.Hex.Parity
