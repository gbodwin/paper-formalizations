import PolynomialVFT.Memory

namespace PolynomialVFT.Memory
open Propagation
variable {n : ℕ}

def pass (R : Table n) (f : Fin n → Bits n × ℕ) : List (Fin n) → Table n × ℕ
  | [] => (R,0)
  | i::l =>
    let z := pass R f l
    let a := f i
    (z.1.set i.val a.1,z.2 + (a.2+8))

theorem pass_eq (R : Table n) (f : Fin n → Bits n × ℕ)
    (g : Node (Fin n) → Row (Fin n) × ℕ)
    (h : ∀ i, g (tag i) = (bits (f i).1,(f i).2)) (l : List (Fin n)) :
    sweep (matrix R) g (l.map tag) = (matrix (pass R f l).1,(pass R f l).2) := by
  induction l with
  | nil => simp [pass,sweep]
  | cons i l ih => simp [pass,sweep,ih,h,write_source]

structure Store (n : ℕ) where
  out : Lists n
  table : Table n
  time : ℕ
  charge : ℕ

def initialStore (n : ℕ) : Store n :=
  ⟨Vector.replicate n [],Vector.ofFn fun i => Vector.ofFn fun j => decide (i = j),0,4*n^2⟩

def query (z : Store n) (i j : Fin n) : Bool := z.table[i.val][j.val]

def write (z : Store n) (a : Edge n) : Store n :=
  let out := attach z.out a
  let f := fun i : Fin n =>
    let row := z.table[i.val]
    visit out (z.time+1) row (if row[a.1.val] then [a.2] else [])
  let w := pass z.table f (List.finRange n)
  ⟨out,w.1,z.time+1,z.charge+w.2+4⟩

def domain (n : ℕ) := (List.finRange n).map tag
def view (z : Store n) : State (Fin n) := ⟨domain n,lists z.out,matrix z.table,z.time,z.charge⟩

theorem initial_eq (n : ℕ) : view (initialStore n) = start (domain n) := by
  have hl : (domain n).length = n := by simp [domain]
  unfold view initialStore start
  simp only [hl]
  congr 1
  · funext ⟨i,j⟩
    simp [lists]
  · funext ⟨i,j⟩ ⟨k,t⟩
    by_cases hj : j = 0
    · subst j
      by_cases ht : t = 0
      · subst t
        simp [matrix,bits]
      · simp [matrix,bits,Ne.symm ht,ht]
    · simp [matrix,hj]

theorem write_eq (z : Store n) (a : Edge n) :
    view (write z a) = push (view z) (edge a) := by
  let f := fun i : Fin n =>
    let row := z.table[i.val]
    visit (attach z.out a) (z.time+1) row (if row[a.1.val] then [a.2] else [])
  let g := fun i => refresh (lists z.out) (edge a) z.time (matrix z.table i)
  have hg (i : Fin n) : g (tag i) = (bits (f i).1,(f i).2) := by
    unfold g f refresh
    rw [← attach_eq,read_source]
    have hs : seed (bits z.table[i.val]) (edge a) =
        (if z.table[i.val][a.1.val] then [a.2] else []).map tag := by
      simp only [edge,seed,read_bit]
      split <;> simp
    rw [hs,visit_eq]
  have ht := pass_eq z.table f g hg (List.finRange n)
  unfold view write push
  dsimp only
  rw [attach_eq]
  unfold domain
  dsimp only [g] at ht
  rw [ht]

theorem simulate (E : List (Edge n)) (z : Store n) :
    view (E.foldl write z) = (E.map edge).foldl push (view z) := by
  induction E generalizing z with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons,List.map_cons,List.foldl_cons,ih,write_eq]
end PolynomialVFT.Memory
