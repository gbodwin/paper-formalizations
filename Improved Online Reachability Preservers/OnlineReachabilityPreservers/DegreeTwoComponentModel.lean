import OnlineReachabilityPreservers.DegreeTwoBlockOrder
import OnlineReachabilityPreservers.CyclicPhaseSelection

/-! Coordinates and degree-one phase masks on degree-two components. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- Adjacency in cyclic coordinates, including the wrap edge. -/
theorem cycleGraph_adj_positions {n : ℕ} {a b : Fin (n+3)} :
    (cycleGraph (n+3)).Adj a b ↔
    a.val+1 = b.val ∨ b.val+1 = a.val ∨
      (a.val = 0 ∧ b.val+1 = n+3) ∨ (b.val = 0 ∧ a.val+1 = n+3) := by
  rw [cycleGraph_adj]
  simp only [sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add, Fin.val_one]
  have step (x : Fin (n+3)) :
      (x.val+1) % (n+3) = if x.val+1 = n+3 then 0 else x.val+1 := by
    split
    · rename_i h
      rw [h,Nat.mod_self]
    · rename_i h
      apply Nat.mod_eq_of_lt
      have := x.isLt
      omega
  rw [step,step]
  split <;> split <;> omega

/-- Linear coordinates on a path component. -/
def lineCoordinateGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a.val+1=b.val ∨ b.val+1=a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (by omega) (by omega)⟩

/-- A finite connected component of maximum degree two has either path
coordinates or cyclic coordinates. -/
inductive DegreeTwoComponentModel {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) where
  | line (n : ℕ) (positive : 0 < n) (loc : Fin n ≃ ↥c.supp)
      (edges : ∀ a b, G.Adj (loc a).val (loc b).val ↔ (lineCoordinateGraph n).Adj a b)
  | ring (n : ℕ) (loc : Fin (n+3) ≃ ↥c.supp)
      (edges : ∀ a b, G.Adj (loc a).val (loc b).val ↔ (cycleGraph (n+3)).Adj a b)
      (closed : ∃ (v : V) (walk : G.Walk v v), walk.IsCycle ∧ walk.length = n+3)

namespace DegreeTwoComponentModel

variable {V : Type*} {G : SimpleGraph V} {c : G.ConnectedComponent}

/-- The component's number of vertices. -/
def size : DegreeTwoComponentModel G c → ℕ
  | .line n _ _ _ => n
  | .ring n _ _ _ => n+3

theorem size_pos (model : DegreeTwoComponentModel G c) : 0 < model.size := by
  cases model with
  | line n positive => exact positive
  | ring n => exact Nat.succ_pos _

/-- The bijection from coordinate positions to vertices. -/
def position : (model : DegreeTwoComponentModel G c) → Fin model.size ≃ ↥c.supp
  | .line _ _ loc _ => loc
  | .ring _ loc _ _ => loc

/-- Adjacency in the component's coordinates. -/
def graph : (model : DegreeTwoComponentModel G c) → SimpleGraph (Fin model.size)
  | .line n _ _ _ => lineCoordinateGraph n
  | .ring n _ _ _ => cycleGraph (n+3)

theorem adjacency (model : DegreeTwoComponentModel G c) (a b : Fin model.size) :
    G.Adj (model.position a).val (model.position b).val ↔ model.graph.Adj a b := by
  cases model with
  | line _ _ _ edges => exact edges a b
  | ring _ _ edges _ => exact edges a b

open scoped Classical in
theorem size_eq_card [Fintype V] (model : DegreeTwoComponentModel G c) :
    model.size = (univ.filter (fun v : V => v ∈ c.supp)).card := by
  rw [← Fintype.card_fin (n := model.size), Fintype.card_congr model.position,
    Fintype.card_of_subtype]
  intro x
  simp

end DegreeTwoComponentModel

open scoped Classical in
/-- Construct the coordinate model from a spanning path. The only
possible non-path edge is a genuine closing edge, with at least three
vertices in its component. -/
theorem degreeTwo_component_model_of_local_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) (degree : ∀ v ∈ c.supp, G.degree v ≤ 2) :
    Nonempty (DegreeTwoComponentModel G c) := by
  obtain ⟨u,v,path,simple,span,edges⟩ := degreeTwo_component_path_of_local_degree G c degree
  let pos (a : Fin (path.length+1)) : ↥c.supp :=
    ⟨path.getVert a.val,(span _).mp (SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr
      ⟨a.val,rfl,Nat.le_of_lt_succ a.isLt⟩)⟩
  have pinj : Function.Injective pos := by
    intro a b eq
    apply Fin.ext
    exact simple.getVert_injOn (show a.val ≤ path.length from Nat.le_of_lt_succ a.isLt)
      (show b.val ≤ path.length from Nat.le_of_lt_succ b.isLt) (congrArg Subtype.val eq)
  have psurj : Function.Surjective pos := by
    intro x
    obtain ⟨a,e,one⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ((span _).mpr x.property)
    exact ⟨⟨a,by omega⟩,Subtype.ext e⟩
  let loc := Equiv.ofBijective pos ⟨pinj,psurj⟩
  have adjacent {a b : Fin (path.length+1)} (one : a.val+1=b.val) :
      G.Adj (loc a).val (loc b).val := by
    have step := path.adj_getVert_succ (i := a.val) (by have := b.isLt; omega)
    change G.Adj (path.getVert a.val) (path.getVert b.val)
    exact one ▸ step
  by_cases closing : 2 ≤ path.length ∧ G.Adj v u
  · let n := path.length-2
    have lengthEq : path.length+1 = n+3 := by dsimp [n]; have := closing.1; omega
    let cycLoc : Fin (n+3) ≃ ↥c.supp := (finCongr lengthEq.symm).trans loc
    have cycle : (path.cons closing.2).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff path closing.2).mpr
        ⟨simple, fun on => by
          have one := simple.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ on)
          omega⟩
    have exactLength : (path.cons closing.2).length = n+3 := by simpa using lengthEq
    refine ⟨.ring n cycLoc ?_ ⟨v,path.cons closing.2,cycle,exactLength⟩⟩
    intro a b
    rw [cycleGraph_adj_positions]
    change G.Adj (path.getVert a.val) (path.getVert b.val) ↔ _
    constructor
    · intro h
      have av := a.isLt
      have bv := b.isLt
      have E := edges a.val b.val (by omega) (by omega) h
      omega
    · rintro (near | near | ⟨first,last⟩ | ⟨first,last⟩)
      · have av := a.isLt
        have bv := b.isLt
        exact adjacent (a := ⟨a.val,by omega⟩) (b := ⟨b.val,by omega⟩) near
      · have av := a.isLt
        have bv := b.isLt
        exact (adjacent (a := ⟨b.val,by omega⟩) (b := ⟨a.val,by omega⟩) near).symm
      · have bLast : b.val=path.length := by omega
        simpa only [first,bLast,path.getVert_zero,path.getVert_length] using closing.2.symm
      · have aLast : a.val=path.length := by omega
        simpa only [first,aLast,path.getVert_zero,path.getVert_length] using closing.2
  · refine ⟨.line (path.length+1) (by omega) loc ?_⟩
    intro a b
    constructor
    · intro h
      change G.Adj (path.getVert a.val) (path.getVert b.val) at h
      change a.val+1=b.val ∨ b.val+1=a.val
      rcases edges a.val b.val (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) h with
        near | near | ⟨first,last⟩ | ⟨first,last⟩
      · exact Or.inl near
      · exact Or.inr near
      · have edge : G.Adj v u := by
          simpa only [first,last,path.getVert_zero,path.getVert_length] using h.symm
        have short : path.length < 2 := by
          by_contra! large
          exact closing ⟨large,edge⟩
        have diff : a.val ≠ b.val := fun eq => h.ne (congrArg path.getVert eq)
        omega
      · have edge : G.Adj v u := by
          simpa only [first,last,path.getVert_zero,path.getVert_length] using h
        have short : path.length < 2 := by
          by_contra! large
          exact closing ⟨large,edge⟩
        have diff : a.val ≠ b.val := fun eq => h.ne (congrArg path.getVert eq)
        omega
    · rintro (near | near)
      · exact adjacent near
      · exact (adjacent near).symm

open scoped Classical in
/-- Specialization to a graph whose whole vertex set has maximum degree two. -/
theorem degreeTwo_component_model {V : Type*} [Fintype V] {G : SimpleGraph V}
    (degree : ∀ v, G.degree v ≤ 2) (c : G.ConnectedComponent) :
    Nonempty (DegreeTwoComponentModel G c) :=
  degreeTwo_component_model_of_local_degree c (fun v _ => degree v)

/-- Keep the first two positions of each consecutive block of three.
Truncating to the floor count also omits the last position of the cycle. -/
def cycleDegreeOneTemplate (n : ℕ) : Finset (Fin (n+3)) :=
  univ.image fun a : Fin (2*(n+3)/3) =>
    ⟨3*(a.val/2)+a.val%2,by have := a.isLt; omega⟩

theorem cycleDegreeOneTemplate_card (n : ℕ) :
    (cycleDegreeOneTemplate n).card = 2*(n+3)/3 := by
  rw [cycleDegreeOneTemplate,card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b same
  have positions : 3*(a.val/2)+a.val%2 = 3*(b.val/2)+b.val%2 := congrArg Fin.val same
  exact Fin.ext (by omega)

private theorem cycleDegreeOneTemplate_bounds {n : ℕ} {a : Fin (n+3)}
    (member : a ∈ cycleDegreeOneTemplate n) :
    a.val+1 < n+3 ∧ a.val % 3 ≠ 2 := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp member
  have ht := t.isLt
  change 3*(t.val/2)+t.val%2+1 < n+3 ∧ (3*(t.val/2)+t.val%2)%3 ≠ 2
  omega

theorem cycleDegreeOneTemplate_safe (n : ℕ) :
    HasAtMostOneNeighbor (cycleGraph (n+3)).Adj (cycleDegreeOneTemplate n) := by
  intro x y z hx hy hz xy xz
  have xb := cycleDegreeOneTemplate_bounds hx
  have yb := cycleDegreeOneTemplate_bounds hy
  have zb := cycleDegreeOneTemplate_bounds hz
  have nearY := cycleGraph_adj_positions.mp (xy.elim id SimpleGraph.Adj.symm)
  have nearZ := cycleGraph_adj_positions.mp (xz.elim id SimpleGraph.Adj.symm)
  exact Fin.ext (by omega)

/-- With both exceptional lengths excluded, the template keeps at least
three fifths of every cycle. -/
theorem cycleDegreeOneTemplate_three_fifths {n : ℕ} (four : n+3 ≠ 4) (seven : n+3 ≠ 7) :
    3*(n+3) ≤ 5*(cycleDegreeOneTemplate n).card := by
  rw [cycleDegreeOneTemplate_card]
  by_cases large : 8 ≤ n+3
  · omega
  · have small : n ≤ 4 := by omega
    interval_cases n <;> omega

theorem pathResidueSelection_degreeOne {n : ℕ} (phase : Fin 3) :
    HasAtMostOneNeighbor (lineCoordinateGraph n).Adj (pathResidueSelection n phase) := by
  intro x y z hx hy hz xy xz
  have nearY : x.val+1=y.val ∨ y.val+1=x.val := xy.elim id (fun h => SimpleGraph.Adj.symm h)
  have nearZ : x.val+1=z.val ∨ z.val+1=x.val := xz.elim id (fun h => SimpleGraph.Adj.symm h)
  rcases nearY with forwardY | backY <;> rcases nearZ with forwardZ | backZ
  · exact Fin.ext (by omega)
  · exact False.elim (pathResidueSelection_no_triple phase backZ forwardY hz hx hy)
  · exact False.elim (pathResidueSelection_no_triple phase backY forwardZ hy hx hz)
  · exact Fin.ext (by omega)

/-- The rotated template keeps an unordered edge in at most one third
of its phases. -/
theorem cycleDegreeOneTemplate_edge_le_one_third {n : ℕ} {a b : Fin (n+3)}
    (edge : (cycleGraph (n+3)).Adj a b) :
    3*((univ : Finset (Fin (n+3))).filter
      (fun phase => a ∈ cycleRotatedSelection (cycleDegreeOneTemplate n) phase ∧
        b ∈ cycleRotatedSelection (cycleDegreeOneTemplate n) phase)).card ≤ n+3 := by
  rcases cycleGraph_adj.mp edge with next | next
  · have eq : a = b+1 := by rwa [sub_eq_iff_eq_add'] at next
    rw [eq]
    simpa only [and_comm] using cycleRotatedSelection_edge_le_one_third _
      (cycleDegreeOneTemplate_safe n) b
  · have eq : b = a+1 := by rwa [sub_eq_iff_eq_add'] at next
    rw [eq]
    exact cycleRotatedSelection_edge_le_one_third _ (cycleDegreeOneTemplate_safe n) a

end OnlineReachabilityPreservers
