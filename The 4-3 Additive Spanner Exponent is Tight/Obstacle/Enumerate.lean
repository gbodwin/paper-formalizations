import Additive.Box
import Additive.Deletion

/-! Executable finite tables. Their order is part of the data format. -/
namespace Obstacle
open AdditiveLB AdditiveLB.Box

structure Table (α : Type) where
  rows : List α
  unique : rows.Nodup
  complete : ∀ x, x ∈ rows

namespace Table
variable {α β : Type}

theorem size (t : Table α) [Fintype α] : t.rows.length = Fintype.card α := by
  classical
  have full : t.rows.toFinset = Finset.univ := by ext x; simp [t.complete x]
  rw [← List.toFinset_card_of_nodup t.unique, full, Finset.card_univ]

def pair (a : Table α) (b : Table β) : Table (α × β) where
  rows := a.rows.product b.rows
  unique := a.unique.product b.unique
  complete := by rintro ⟨x,y⟩; exact List.mem_product.mpr ⟨a.complete x,b.complete y⟩

def fin (n : ℕ) : Table (Fin n) where
  rows := List.finRange n
  unique := List.nodup_finRange n
  complete := List.mem_finRange

def bit : Table Bool where
  rows := [false,true]
  unique := by decide
  complete := by decide

private def extend {d n : ℕ} (p : Fin n × (Fin d → Fin n)) : Fin (d+1) → Fin n :=
  Fin.cons (α := fun _ ↦ Fin n) p.1 p.2

private theorem extend_inj {d n : ℕ} : Function.Injective (@extend d n) := by
  intro p q e
  apply Prod.ext
  · simpa only [extend,Fin.cons_zero] using congrFun e 0
  · funext j
    simpa only [extend,Fin.cons_succ] using congrFun e j.succ

def grid (n : ℕ) : (d : ℕ) → Table (Fin d → Fin n)
  | 0 => ⟨[Fin.elim0], by simp, fun x ↦ List.mem_singleton.mpr (Subsingleton.elim x _)⟩
  | d+1 =>
    let t := (fin n).pair (grid n d)
    ⟨t.rows.map extend,t.unique.map extend_inj,fun f ↦
      List.mem_map.mpr ⟨(f 0,Fin.tail f),t.complete _,Fin.cons_self_tail f⟩⟩

end Table
open Table

abbrev V (d k m : ℕ) := Point d k m
abbrev P (d k m : ℕ) := Pair d k m
abbrev Labels (d k m : ℕ) := P d k m × P d k m
abbrev Chains (d k m : ℕ) := Arc (V d k m) (P d k m) k
abbrev Nodes (d k m : ℕ) := Node (V d k m) (P d k m) k

def points (d k m : ℕ) : Table (V d k m) :=
  (grid (2*(k*m)) d).pair (fin ((d+2)*k*m^2))

def pairs (d k m : ℕ) : Table (P d k m) :=
  (grid m d).pair ((grid (k*m) d).pair (fin (m^2)))

def demands (d k m : ℕ) : Table (Labels d k m) := (pairs d k m).pair (pairs d k m)

def arcs (d k m : ℕ) : Table (Chains d k m) :=
  bit.pair ((pairs d k m).pair ((fin k).pair (points d k m)))

def vertices (d k m : ℕ) : Table (Nodes d k m) :=
  (arcs d k m).pair (fin (Base.radius k+1))

def vCount (d k m : ℕ) := (2*(k*m))^d*((d+2)*k*m^2)
def pCount (d k m : ℕ) := m^d*((k*m)^d*m^2)
def aCount (d k m : ℕ) := 2*(pCount d k m*(k*vCount d k m))
def nCount (d k m : ℕ) := aCount d k m*(6*k+2)

open Fintype in
theorem counts (d k m : ℕ) :
    (points d k m).rows.length = vCount d k m ∧
    (pairs d k m).rows.length = pCount d k m ∧
    (demands d k m).rows.length = (pCount d k m)^2 ∧
    (arcs d k m).rows.length = aCount d k m ∧
    (vertices d k m).rows.length = nCount d k m := by
  have v : card (V d k m) = vCount d k m := by
    unfold V Point vCount
    rw [card_prod,card_fun,card_fin,card_fin,card_fin]
  have p : card (P d k m) = pCount d k m := by
    unfold P Pair Dir pCount
    rw [card_prod,card_prod,card_fun,card_fun,card_fin,card_fin,card_fin,card_fin]
  have a : card (Chains d k m) = aCount d k m := by
    unfold Chains Arc aCount
    rw [card_prod,card_prod,p,card_prod,card_fin,v,card_bool]
  rw [Table.size,Table.size,Table.size,Table.size,Table.size]
  refine ⟨v,p,?_,a,?_⟩
  · unfold Labels
    rw [card_prod,p,pow_two]
  · change card (Chains d k m × Fin (Base.radius k+1)) = _
    rw [card_prod,a,card_fin]
    rfl

end Obstacle
