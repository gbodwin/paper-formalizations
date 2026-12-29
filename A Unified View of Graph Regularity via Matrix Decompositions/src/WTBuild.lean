import WTKeys
open Finset
namespace GraphRegularity.WT
open Machine Cost DPTime TableRun
variable {α β : Type} (f : α → β) (g : α → α → Timed Bool) (k : β → β → Timed Bool)
variable (spec : ∀ x y, (k (f x) (f y)).1 = (g x y).1)
include spec in
theorem seen_map (x : α) (L : List α) : (seen k (f x) (L.map f)).1 = (seen g x L).1 := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,seen,seen,spec]
    split <;> simp only [ih]

include spec in
theorem compress_map (L : List α) :
    (compress k (L.map f)).1 = (compress g L).1.map f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,compress,compress]
    dsimp only
    rw [ih,seen_map f g k spec x]
    split <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V] {n r a : ℕ}
variable (e : Fin n ≃ V) (w : V → ℚ) (C : Fin r → Cut V) (d : ℕ)

def pairs (X Y : List (Row n)) := X.flatMap fun x => Y.map (unite x)
omit [Fintype V] in
theorem pairs_eq (X Y : List (Finset V)) :
    pairs (X.map (encode e)) (Y.map (encode e)) = (merge X Y).map (encode e) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    unfold pairs merge at *
    simp only [List.map_cons,List.flatMap_cons,List.map_append,ih]
    simp only [List.map_map,Function.comp_def,
      unite_eq]

def localCost (n : ℕ) (left total : ℕ) :=
  (20*n+32)*(1+left+total+total*total)

/-- Each row is a materialized n-bit array. Carry the node union up the tree
once, and only recompute keys on demand in the short-circuit duplicate search.
Local padding includes linear array generation, the outer traversal, one row
per pair and one comparison-control slot per ordered pair of candidates. -/
def buildRows (a : ℕ) : Dynamic.Tree V → Timed (Row n × List (Row n))
  | .leaf v =>
    let x := singleton n (e.symm v)
    ((x,[blank n,x]),20*n+32)
  | .fork l s =>
    let x := buildRows a l
    let y := buildRows a s
    let u := unite x.1.1 y.1.1
    let F := pairs x.1.2 y.1.2
    let z := compress (keyCmp e w C d a u) F
    ((u,z.1),x.2+y.2+(z.2+localCost n x.1.2.length F.length))

variable (h : ∀ i, Bits a (w i:ℝ)) (hd : d ≤ a)
include h hd
theorem rows_eq (t : Dynamic.Tree V) :
    (buildRows e w C d a t).1 = (encode e (labels t), (build w C d t).1.map (encode e)) := by
  induction t with
  | leaf v => simp only [buildRows,labels,TableRun.build,List.map_cons,List.map_nil,singleton_eq,blank_eq e]
  | fork l s ih jh =>
    rw [buildRows,TableRun.build,labels]
    dsimp only
    rw [ih,jh]
    dsimp only
    rw [unite_eq,pairs_eq,compress_map _ _ _ (cmp_eq e w C d h hd _)]

def perNode (n r a : ℕ) := keyCharge n r a + (20*n+32)
omit h hd [Fintype V] [DecidableEq V] in
theorem room {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    localCost n x y ≤ (20*n+32)*charge m := by
  apply Nat.mul_le_mul_left
  have u := Nat.mul_le_mul hy hy
  unfold charge
  nlinarith

omit h hd [Fintype V] [DecidableEq V] in
theorem self_bound {x m : ℕ} (hx : x*x ≤ m) : x ≤ m := by
  have := Nat.le_self_pow (by decide : 2 ≠ 0) x
  rw [sq] at this
  exact this.trans hx

theorem tree_bound {m : ℕ}
    (p : ∀ l s, (build w C d l).1.length * (build w C d s).1.length ≤ m)
    (t : Dynamic.Tree V) (ht : Dynamic.Valid t) :
    let slot := perNode n r a * charge m
    (buildRows e w C d a t).2 + slot ≤ 2*(Dynamic.nodes t).card*slot := by
  intro slot
  induction t with
  | leaf v =>
    have z : 20*n+32 ≤ slot := (Nat.le_add_left _ (keyCharge n r a)).trans
      (Nat.le_mul_of_pos_right _ (by unfold charge; positivity))
    simp only [buildRows,Dynamic.nodes,card_singleton,mul_one,two_mul]
    exact Nat.add_le_add_right z _
  | fork l s ih jh =>
    obtain ⟨hl,hs,dis⟩ := ht
    let x := (buildRows e w C d a l).1
    let y := (buildRows e w C d a s).1
    let F := pairs x.2 y.2
    have hx : x.2.length ≤ m := by
      simp only [x,rows_eq e w C d h hd,List.length_map]
      exact self_bound (p l l)
    have hf : F.length ≤ m := by
      simp only [F,x,y,rows_eq e w C d h hd,pairs_eq,List.length_map,merge_length]
      exact p l s
    let u := unite x.1 y.1
    have cmp := (compress_cost _ (cmp_time e w C d h hd u) F).2
    have c : (compress (keyCmp e w C d a u) F).2+localCost n x.2.length F.length ≤ slot := by
      unfold slot perNode
      rw [add_mul]
      exact Nat.add_le_add
        (cmp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hf.trans (Nat.le_add_right _ 2)) 2)))
        (room hx hf)
    rw [← labels_eq,labels,labels_eq,labels_eq,card_union_of_disjoint dis,mul_add,add_mul]
    have z := Nat.add_le_add (ih hl) (jh hs)
    rw [buildRows]
    dsimp only
    apply le_trans _ z
    change _ + ((_ : ℕ) + _) + _ ≤ _
    unfold u F x y at c
    omega

end GraphRegularity.WT
