import PartialEFT.Layer

namespace PartialEFT.Meter
open Finset Graph
variable {V E : Type} [LinearOrder V] [LinearOrder E]

def cut (G : Graph V E) (A : List V) (n r : ℕ) (e : E) (L : List E) (f : ℕ) : M Bool :=
  let h := hop G A L (G.left e) (G.right e) r n
  match h.1 with
  | none => (true,h.2+1)
  | some p => match f with
    | 0 => (false,h.2+1)
    | b+1 =>
      let S := remove L p
      let z := cut G A n r e S.1 b
      (z.1,h.2+S.2+z.2+1)

def loop (G : Graph V E) (A : List V) (n r f : ℕ) : List E → M (List E)
  | [] => ([],1)
  | e::p =>
    let old := loop G A n r f p
    let b := cut G A n r e old.1 f
    if b.1 then
      let u := ins e old.1
      (u.1,old.2+b.2+u.2+1)
    else (old.1,old.2+b.2+1)

def execute (G : Graph V E) (A : List V) (L : List E) (k f : ℕ) :=
  let vs := sort A
  let es := sort L
  let n := size vs.1
  let desc := reverse es.1 []
  let z := loop G vs.1 n.1 (2*k-1) f desc.1
  (z.1,vs.2+es.2+n.2+desc.2+z.2+1)

def unitCost (n m : ℕ) := hopCost n m + scanCost m (n+2) + 1

def iteration (n m : ℕ) := (m+1)*unitCost n m + (m+1) + 1

def bound (n m : ℕ) := (n+1)^2+(m+1)^2+(n+1)+(m+1)+(1+m*iteration n m)+1

variable [Fintype V]

theorem cut_value (G : Graph V E) (D : Finset E) (r f : ℕ) (e : E) :
    (cut G (verts V) (Fintype.card V) r e (D.sort (· ≤ ·)) f).1 =
    (G.decideCut e r D f).1 := by
  induction f generalizing D with
  | zero =>
    rw [cut,decideCut]
    simp only [hop_value]
    cases G.search D (G.left e) (G.right e) r <;> rfl
  | succ f ih =>
    rw [cut,decideCut]
    simp only [hop_value]
    cases G.search D (G.left e) (G.right e) r with
    | none => rfl
    | some p => simp only [remove_value,ih]

theorem cap {G : Graph V E} {D : Finset E} {s t : V} {r : ℕ} {p : List E}
    (hit : G.search D s t r = some p) : p.length ≤ Fintype.card V := by
  have a : G.search D s t (Fintype.card V ⊓ r) = some p := by
    unfold search at *
    rw [show min (Fintype.card V ⊓ r) (Fintype.card V) = min r (Fintype.card V) by
      omega]
    exact hit
  exact (search_yes a).2.trans inf_le_left

theorem cut_cost (G : Graph V E) (D : Finset E) (r f : ℕ) (e : E) (m : ℕ) (h : D.card ≤ m) :
    (cut G (verts V) (Fintype.card V) r e (D.sort (· ≤ ·)) f).2 ≤
    (G.decideCut e r D f).2 * unitCost (Fintype.card V) m := by
  induction f generalizing D with
  | zero =>
    have a := hop_cost G D (G.left e) (G.right e) r
    have b : hopCost (Fintype.card V) D.card ≤ hopCost (Fintype.card V) m := by
      unfold hopCost passCost rowCost scanCost
      gcongr
    rw [cut,decideCut]
    simp only [hop_value]
    cases G.search D (G.left e) (G.right e) r <;>
      simp only [one_mul,unitCost] <;> omega
  | succ f ih =>
    have a := hop_cost G D (G.left e) (G.right e) r
    have b : hopCost (Fintype.card V) D.card ≤ hopCost (Fintype.card V) m := by
      unfold hopCost passCost rowCost scanCost
      gcongr
    rw [cut,decideCut]
    simp only [hop_value]
    cases eq : G.search D (G.left e) (G.right e) r with
    | none => simp only [one_mul,unitCost]; omega
    | some p =>
      have c := ih (D \ p.toFinset) ((card_le_card sdiff_subset).trans h)
      have d : (remove (D.sort (· ≤ ·)) p).2 ≤ scanCost m (Fintype.card V+2) := by
        apply (remove_cost _ _).trans
        rw [length_sort]
        have := cap eq
        unfold scanCost
        gcongr
      simp only [remove_value,Nat.succ_mul]
      unfold unitCost at *
      omega

theorem loop_value (G : Graph V E) (p : List E) (r f : ℕ) :
    (loop G (verts V) (Fintype.card V) r f p).1 =
      (G.timedScan r f p).1.sort (· ≤ ·) := by
  induction p with
  | nil => simp [loop,timedScan]
  | cons e p ih =>
    simp only [loop,timedScan,ih,cut_value]
    split <;> simp [ins_value]

theorem loop_cost (G : Graph V E) (p : List E) (r f m : ℕ) (h : p.length ≤ m) :
    (loop G (verts V) (Fintype.card V) r f p).2 ≤ 1+p.length*iteration (Fintype.card V) m := by
  induction p with
  | nil => simp [loop]
  | cons e p ih =>
    have small : p.length ≤ m := by simp at h; omega
    specialize ih small
    let D := (G.timedScan r f p).1
    have le : D.card ≤ m := (G.outer_calls r f p).1.trans small
    have cost := (cut_cost G D r f e m le).trans (Nat.mul_le_mul_right _
      ((G.decideCut_calls e r D f).trans (Nat.add_le_add_right le _)))
    have add := ins_cost e (D.sort (· ≤ ·))
    rw [length_sort] at add
    simp only [loop,loop_value,List.length_cons,Nat.succ_mul]
    unfold D at *
    unfold iteration at *
    split <;> simp only <;> omega

theorem execute_value (G : Graph V E) (A : List V) (L : List E) (k f : ℕ)
    (all : A.toFinset = univ) :
    (execute G A L k f).1 = (G.run (2*k-1) f L.toFinset).1.sort (· ≤ ·) := by
  simp only [execute,sort_value,all,size_spec,length_sort,card_univ,reverse_spec,
    List.append_nil,run]
  exact loop_value _ _ _ _

theorem execute_cost (G : Graph V E) (A : List V) (L : List E) (k f : ℕ)
    (all : A.toFinset = univ) :
    (execute G A L k f).2 ≤ bound A.length L.length := by
  have n : Fintype.card V ≤ A.length := by
    simpa [all] using List.toFinset_card_le A
  have m := List.toFinset_card_le L
  have le : (L.toFinset.sort (· ≤ ·)).reverse.length ≤ L.length := by simpa using m
  have b := loop_cost G _ (2*k-1) f _ le
  have mono : iteration (Fintype.card V) L.length ≤ iteration A.length L.length := by
    unfold iteration unitCost hopCost passCost rowCost scanCost
    gcongr
  have a := b.trans (Nat.add_le_add_left (Nat.mul_le_mul le mono) _)
  simp only [execute,sort_value,all,size_spec,length_sort,card_univ,reverse_spec,
    List.append_nil,bound]
  unfold verts at a
  have := sort_cost A
  have := sort_cost L
  omega

end PartialEFT.Meter
