import Ram.Exact
namespace Directed.Ram
open Finset
variable {V : Type} [LinearOrder V] [Fintype V] (G : V → V → Prop) [DecidableRel G]
    (K : ℕ)

def row (f : V → ℕ) := table (ids V) f

def scan (w d : Store V ℕ) (a : V) (z : ℕ) : List V → Paid ℕ
 | [] => (z,1)
 | i::l =>
   let t := scan w d a z l
   if G a i then
      let p := get 0 i w
      let q := get 0 i d
      (min (p.1+q.1) t.1,t.2+p.2+q.2+9)
   else (t.1,t.2+4)

theorem row_read (u : V → ℕ) (i : V) : (get 0 i (row u)).1 = u i :=
  get_eq _ _ (ids_all i)

theorem row_fee (u : V → ℕ) (i : V) : (get 0 i (row u)).2 ≤ 1+5*Fintype.card V := by
  simpa only [row,table,List.length_map,ids_size] using get_fee 0 i (row u)

theorem scan_spec (w d : V → ℕ) (a : V) (z : ℕ) (l : List V) :
    let t := scan G (row w) (row d) a z l
    t.1 = relax G K w d a z l ∧ t.2 ≤ 1+l.length*(11+10*Fintype.card V) := by
  induction l with
  | nil => simp [scan,relax]
  | cons i l ih =>
    have x := row_fee w i
    have y := row_fee d i
    simp only [scan,relax,row_read,ih.1,List.length_cons,Nat.succ_mul l.length]
    have h := ih.2
    split <;> simp only [true_and] <;> omega

def baseTable (b : V) := write (ids V) fun a => (initial G K b a,5)
def rounds (w : Store V ℕ) (b : V) : ℕ → Paid (Store V ℕ)
 | 0 => baseTable G K b
 | k+1 =>
    let q := rounds w b k
    let t := write (ids V) fun a =>
      let p := scan G w q.1 a (initial G K b a) (ids V)
      (p.1,p.2+5)
    (t.1,t.2+q.2+4)

def layerFee (n : ℕ) := 5+n*(13+n*(11+10*n))
theorem rounds_spec (w : V → ℕ) (b : V) (k : ℕ) :
    let t := rounds G K (row w) b k
    t.1 = row (labels G K w b k) ∧ t.2 ≤ (k+1)*layerFee (Fintype.card V) := by
  let n := Fintype.card V
  induction k with
  | zero =>
    refine ⟨write_eq ..,?_⟩
    have h := write_fee (f:=fun a => (initial G K b a,5)) (l:=ids V) (p:=5) (fun _ _ => le_rfl)
    rw [ids_size] at h
    simp only [rounds,baseTable,zero_add,one_mul,layerFee]
    apply h.trans
    exact Nat.add_le_add (by decide) (Nat.mul_le_mul_left _ (by omega))
  | succ k ih =>
    let call (a : V) := scan G (row w) (row (labels G K w b k)) a (initial G K b a) (ids V)
    have c (a : V) : (call a).2 ≤ 1+n*(11+10*n) := by
      simpa [call,n] using (scan_spec G K w (labels G K w b k) a (initial G K b a) (ids V)).2
    have h := write_fee (f:=fun a => ((call a).1,(call a).2+5)) (l:=ids V)
      (p:=1+n*(11+10*n)+5) (fun a _ => Nat.add_le_add_right (c a) 5)
    rw [ids_size,show 1+n*(11+10*n)+5+7=13+n*(11+10*n) by omega] at h
    have q := ih.2
    simp only [rounds,ih.1,Nat.succ_mul (k+1)]
    constructor
    · simp only [write_eq,row,labels]
      congr 1
      funext a
      exact (scan_spec G K w _ a _ _).1
    change (write (ids V) (fun a => ((call a).1,(call a).2+5))).2 +
      (rounds G K (row w) b k).2 + 4 ≤ _
    unfold layerFee at *
    unfold n at *
    omega
end Directed.Ram
