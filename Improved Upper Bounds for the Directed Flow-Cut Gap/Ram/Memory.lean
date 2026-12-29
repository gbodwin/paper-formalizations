import Ram.Grid
namespace Directed.Ram
open Serial Difference
variable {N X : Type} [Fintype N] [LinearOrder N]

def squareStore (f : N → N → Paid X) :=
  write (ids N) (fun i => write (ids N) (f i))
def atCell (x : X) (s : Store N (Store N X)) (i j : N) :=
  let a := get [] i s
  let b := get x j a.1
  (b.1,a.2+b.2+2)
def squareFee (r b : ℕ) := 1+r*(1+r*(b+7)+7)
def cellFee (r : ℕ) := (1+5*r)+(1+5*r)+2

theorem square_spec (f : N → N → Paid X) (x : X) {b : ℕ} (h : ∀ i j,(f i j).2 ≤ b) :
    let t := squareStore f
    let r := Fintype.card N
    t.2 ≤ squareFee r b ∧ ∀ i j, (atCell x t.1 i j).1 = (f i j).1 ∧
      (atCell x t.1 i j).2 ≤ cellFee r := by
  intro t r
  constructor
  · unfold t squareStore
    apply le_trans (write_fee (p:=1+r*(b+7)) ?_)
    · simp [squareFee,r]
    intro i _
    simpa [r] using write_fee (l:=ids N) (f:=f i) (fun j _ => h i j)
  intro i j
  let g := fun a => (write (ids N) (f a)).1
  have a : t.1 = table (ids N) g := write_eq ..
  have e : (get [] i t.1).1 = g i := by rw [a,get_eq _ _ (ids_all i)]
  have c := get_fee [] i t.1
  have d := get_fee x j (g i)
  have l : t.1.length = r := by rw [a,table,List.length_map,ids_size]
  have m : (g i).length = r := by simp [g,write_eq,table,r]
  rw [l] at c
  rw [m] at d
  dsimp only [atCell]
  rw [e]
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add c d) _⟩
  unfold g
  rw [write_eq,get_eq _ _ (ids_all j)]

def writeArc (M : N → N → Bool) (b : N) : N → List N → Arcs N → ℕ
 | _,[],D => 12+cellFee (Fintype.card N)+8*D.length
 | a,v::l,D => (12+cellFee (Fintype.card N)+8*D.length)+writeArc M b v l (change M D a v)
def editFee (r h : ℕ) := 12+cellFee r+8*h
omit [Fintype N] in
theorem change_size (M : N → N → Bool) (D : Arcs N) (a b : N) :
    (change M D a b).length ≤ D.length+1 := by
  unfold change; split
  · rfl
  exact (List.length_erase_le ..).trans (Nat.le_succ _)

theorem edit_fee (M : N → N → Bool) (a b : N) (l : List N) (D : Arcs N)
    {h : ℕ} (bnd : D.length+l.length ≤ h) :
    writeArc M b a l D ≤ (l.length+1)*editFee (Fintype.card N) h := by
  induction l generalizing a D with
  | nil => simp [writeArc,editFee] at *; omega
  | cons v l ih =>
    have z := change_size M D a v
    rw [List.length_cons] at bnd
    have p := ih v (change M D a v) (by omega)
    rw [writeArc,List.length_cons,Nat.succ_mul (l.length+1),add_comm _ (editFee ..)]
    exact Nat.add_le_add (by unfold editFee; omega) p
end Directed.Ram
