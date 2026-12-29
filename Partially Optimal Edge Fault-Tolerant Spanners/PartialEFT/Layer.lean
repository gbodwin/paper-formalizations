import PartialEFT.Meter

namespace PartialEFT.Meter
open Finset Graph
variable {V E : Type} [LinearOrder V] {G : Graph V E} {s t : V}

def lookup (x : V) (T : List (Row V E)) :=
  first (fun z : Row V E => (Option.guard (fun u : Row V E => decide (u.1 = x)) z,1)) T

def cross (G : Graph V E) (x : V) (z : Row V E) (L : List E) :=
  first (fun e =>
    (if (G.left e = x ∧ G.right e = z.1) ∨ (G.left e = z.1 ∧ G.right e = x)
      then some (x,e::z.2) else none,1)) L

def best (G : Graph V E) (L : List E) (T : List (Row V E)) (x : V) :=
  let u := lookup x T
  let v := first (fun z => cross G x z L) T
  (u.1.or v.1,u.2+v.2+1)

def build (G : Graph V E) (A : List V) (L : List E) (t : V) : ℕ → M (List (Row V E))
  | 0 => ([(t,[])],1)
  | i+1 =>
    let u := build G A L t i
    let v := collect (best G L u.1) A
    (v.1,u.2+v.2+1)

def hop (G : Graph V E) (A : List V) (L : List E) (s t : V) (r n : ℕ) :=
  let u := build G A L t (min r n)
  let v := lookup s u.1
  (v.1.map Prod.snd,u.2+v.2+1)

theorem lookup_value (x : V) (T : List (Row V E)) :
    (lookup x T).1 = T.find? (fun z => decide (z.1 = x)) := by
  unfold lookup
  rw [first_value]
  change (T.filterMap (Option.guard (fun u : Row V E => decide (u.1 = x)))).head? = _
  rw [List.filterMap_eq_filter,List.head?_filter]

theorem lookup_cost (x : V) (T : List (Row V E)) :
    (lookup x T).2 ≤ scanCost T.length 1 := first_cost _ _ _ (fun _ => le_rfl)

def rowCost (n m : ℕ) := scanCost n 1 + scanCost n (scanCost m 1) + 1
def passCost (n m : ℕ) := scanCost n (rowCost n m) + 1
def hopCost (n m : ℕ) := 1+n*passCost n m+scanCost n 1+1

theorem best_cost (G : Graph V E) (L : List E) (T : List (Row V E)) (x : V) :
    (best G L T x).2 ≤ rowCost T.length L.length := by
  refine Nat.add_le_add_right (Nat.add_le_add (lookup_cost x T) ?_) _
  exact first_cost _ _ _ (fun _ => first_cost _ _ _ (fun _ => le_rfl))

variable [LinearOrder E] {D : Finset E}

theorem best_value (G : Graph V E) (D : Finset E) (T : List (Row V E)) (x : V) :
    (best G (D.sort (· ≤ ·)) T x).1 = (G.choices D T x).head? := by
  simp only [best,lookup_value,first_value,cross,choices,List.head?_append,
    List.head?_filter,List.head?_flatMap,List.head?_filterMap]

variable [Fintype V]
abbrev verts (V : Type) [Fintype V] [LinearOrder V] := (univ : Finset V).sort (· ≤ ·)

theorem build_value (G : Graph V E) (D : Finset E) (t : V) (i : ℕ) :
    (build G (verts V) (D.sort (· ≤ ·)) t i).1 = G.table D t i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [build,collect_value,ih,best_value,table,verts]

theorem build_cost (G : Graph V E) (D : Finset E) (t : V) (i : ℕ) :
    (build G (verts V) (D.sort (· ≤ ·)) t i).2 ≤
      1+i*passCost (Fintype.card V) D.card := by
  induction i with
  | zero => simp [build]
  | succ i ih =>
    simp only [build,build_value,Nat.succ_mul,← add_assoc]
    have b := collect_cost (best G (D.sort (· ≤ ·)) (G.table D t i)) (verts V)
      (rowCost (Fintype.card V) D.card) (fun x => by
        apply (best_cost _ _ _ _).trans
        rw [length_sort]
        have := G.table_rows D t i
        unfold rowCost scanCost
        gcongr)
    simp only [verts,length_sort,card_univ] at b
    unfold verts at ih ⊢
    unfold passCost at *
    omega

theorem hop_value (G : Graph V E) (D : Finset E) (s t : V) (r : ℕ) :
    (hop G (verts V) (D.sort (· ≤ ·)) s t r (Fintype.card V)).1 = G.search D s t r := by
  simp only [hop,build_value,lookup_value,search]

theorem hop_cost (G : Graph V E) (D : Finset E) (s t : V) (r : ℕ) :
    (hop G (verts V) (D.sort (· ≤ ·)) s t r (Fintype.card V)).2 ≤
      hopCost (Fintype.card V) D.card := by
  simp only [hop,build_value,hopCost]
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply (build_cost _ _ _ _).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right _ _)) _
  · apply (lookup_cost _ _).trans
    unfold scanCost
    gcongr
    exact G.table_rows _ _ _

end PartialEFT.Meter
