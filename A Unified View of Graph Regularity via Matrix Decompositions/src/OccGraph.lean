import OccRun
namespace GraphRegularity.Occ
open GraphRegularity.RefineRun GraphRegularity.Uniform
variable {V : Type} {n : ℕ}

structure Result (V : Type) where
  partition : Part V
  node : V → ℚ
  edge : Table V
  cost : ℕ
  calls : ℕ

def Encodes (Y : Result V) (H : Graph V) :=
  (∀ i, (Y.node i:ℝ) = H.node i) ∧ RefineRun.lift Y.edge = H.edge ∧
    ConstantOn Y.partition.f H

def empty (V : Type) [Nonempty V] : Result V :=
  ⟨first V,fun _ => 1,fun _ => 0,0,0⟩

def identityGraph (e : V ≃ Fin n) (A : Table V) : Result V :=
  ⟨discrete e,fun _ => 1,A,0,0⟩

def charge (Y : Result V) (u : ℕ) : Result V := {Y with cost := Y.cost+u}

theorem charged (Y : Result V) (u : ℕ) (H : Graph V) :
    Encodes (charge Y u) H ↔ Encodes Y H := Iff.rfl

theorem empty_ok [Nonempty V] : Encodes (empty V) (Calibration.emptyGraph V) :=
  ⟨fun _ => Rat.cast_one,funext fun _ => Rat.cast_zero,fun _ _ _ _ => rfl⟩

theorem identity_ok {A : Table V} {G : Graph V} (hg : RefineRun.lift A = G.adj)
    (e : V ≃ Fin n) :
    ∃ H, Encodes (identityGraph e A) H ∧ H.adj = G.adj := by
  let H : Graph V := ⟨fun _ => 1,G.adj,fun _ => zero_lt_one,G.adj_nonneg,G.adj_symm⟩
  refine ⟨H,⟨fun _ => Rat.cast_one,hg,?_⟩,?_⟩
  · intro p q hp hq
    exact congrArg H.edge (Prod.ext (e.injective hp) (e.injective hq))
  · funext p; simp [H,Graph.adj,full]

variable [Fintype V]

def edgeAt (A : Table V) (d : V → ℚ) (P : Part V) (p : V × V) : Measured ℚ :=
  let bx := load P.f p.1
  let by' := load P.f p.2
  let b := (bx.1,by'.1)
  let z := binary (· / ·) (numerator A P.f b) (denominator d P.f b)
  (z.1,z.2+bx.2+by'.2)

def finish (c : Config V n) (l : Log V) : Result V :=
  let d := tab c.e (row c.A c.α)
  let H := tab (pairs c.e) (edgeAt c.A d.1 l.best)
  ⟨l.best,d.1,H.1,l.cost+d.2+H.2,l.calls⟩

variable {c : Config V n} {G : Graph V} {Q : Mat V → Cut V}
theorem positive (ok : Correct c G Q) (i : V) : 0 < observed G.adj c.α i :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => G.adj_nonneg _) (Rat.cast_pos.mpr ok.pos)

theorem encoded (ok : Correct c G Q) (l : Log V) :
    Encodes (finish c l) (G.coarse l.best.f (positive ok)) := by
  let d := (tab c.e (row c.A c.α)).1
  have hd (i) : (d i:ℝ) = observed G.adj c.α i := by
    unfold d; rw [tab_eq]; exact row_eq ok.adj _ _
  refine ⟨hd,?_,coarse_constant _ _ _⟩
  funext p
  change (((tab (pairs c.e) (edgeAt c.A d l.best)).1 p):ℝ) = _
  rw [tab_eq]
  let b := block l.best.f p
  change (((numerator c.A l.best.f b).1 / (denominator d l.best.f b).1 : ℚ):ℝ) = _
  rw [Rat.cast_div,num_eq ok.adj,den_eq hd (positive ok)]
  rfl

theorem edge_cost (A : Table V) (d : V → ℚ) (P : Part V) (p : V × V) :
    (edgeAt A d P p).2 = Fintype.card V*Fintype.card V*18+3 := by
  simp [edgeAt,binary,numerator,denominator,addUp,keep,product,atCell,unary,load,Prod.snd_sum]
  ring

def finalCost (m : ℕ) := m*(m*2+1+3)+m*m*(m*m*18+3+3)
theorem finish_cost (c : Config V n) (l : Log V) :
    (finish c l).cost = l.cost + finalCost (Fintype.card V) := by
  unfold finish finalCost
  dsimp only
  rw [tab_cost _ _ (row_cost _ _),tab_cost _ _ (edge_cost _ _ _),Fintype.card_prod,Nat.add_assoc]

end GraphRegularity.Occ
