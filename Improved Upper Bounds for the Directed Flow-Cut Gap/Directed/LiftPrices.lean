import Directed.LiftSlot
namespace Directed.Potential
open Finset Poly Height
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ) {n k e : ℕ} (ix : V ≃ Fin n)

def Priced (x : V → ℚ) (l : Tags n) (y : Fin n → ℚ) :=
  LP.Dual (rows G U a b ix l) Emit.objective y ∧
    dot Emit.objective x = dot (bills G U a b B ix l) y

def tags (p : Packet V n e) : Tags n := fun i => (p.2 i).1
def values (p : Packet V n e) (i : Fin n) := readQ (p.2 i).2

theorem priced_iff (p : Packet V n e) :
    Emit.inspect G U a b ix B p = true ↔
      Paths G U a b B (readX p) ∧ Priced G U a b B ix (readX p) (tags p) (values p) := by
  rw [Emit.inspect_eq]
  have nn (j) : 0 ≤ values p j := by unfold values readQ; positivity
  simp only [Emit.graphCheck,Bool.and_eq_true,Emit.primal_iff,decide_eq_true_eq,Paths,
    Priced,LP.Dual,nn,implies_true,true_and]
  rfl

theorem some_prices {p : Plan V} (h : Valid G U a b B p) :
    let j := Emit.index V
    ∃ l y, Priced G U a b B j (price p.1) l y := by
  intro j
  let R := rowSet G U a b
  let t := bits (4*B)
  let g := Emit.labels j R
  have d := matrix_bound R (input (4*B))
  obtain ⟨u,v,f,q,eq,_,hsmall,s⟩ := small_strong h.project (Emit.zeroDual R)
    (entries R) d.rhs d.cost
  have m : dot Emit.objective (price p.1) = dot (Maker.rhs R B) v :=
    le_antisymm (LP.weak h.project q) (eq.symm.le.trans (h.optimal u f))
  let r := radius (Fintype.card V+1) t
  obtain ⟨slots,hs⟩ := encode_dual (e:=r) g s
    (fun i => grid_small (hsmall.grid i) (le_refl _)) q.1
  let y := fun i => readQ (slots i).2
  let l := fun i => (slots i).1
  refine ⟨l,y,⟨fun i => by unfold y readQ; positivity,fun i => ?_⟩,?_⟩
  · have e := Emit.contract_eq G U a b j (fun k => if i=k then 1 else 0)
      (fun S => if i ∈ S then -1 else 0) slots
    change Emit.objective i ≤ Emit.contract G U a b j (fun k => if i=k then 1 else 0)
      (fun S => if i ∈ S then -1 else 0) slots
    rw [e,show Emit.labels j (rowSet G U a b) = g from rfl,hs]
    apply (q.2 i).trans_eq
    apply sum_congr rfl
    rintro (k|S) _ <;> rfl
  change dot Emit.objective (price p.1) =
    Emit.contract G U a b j (fun _ => 4*B) (fun _ => -1) slots
  rw [Emit.contract_eq,show Emit.labels j (rowSet G U a b) = g from rfl,hs]
  exact m

def packet (e : ℕ) (x : V → ℚ) (l : Tags n) (y : Fin n → ℚ) : Packet V n e :=
  (fun j => Emit.fraction e (x j),fun i => (l i,Emit.fraction e (y i)))

theorem packet_ok {x : V → ℚ} {l : Tags n} {y : Fin n → ℚ}
    (f : Paths G U a b B x) (q : Priced G U a b B ix x l y)
    (m : ∀ i, Small (e+1) (x i)) (s : ∀ i, Small (e+1) (y i)) :
    let p := packet e x l y
    Emit.inspect G U a b ix B p = true ∧ readX p = x := by
  intro p
  have ex : readX p = x := funext fun i => Emit.unpack (m i) (f.1 i)
  have ey : values p = y := funext fun i => Emit.unpack (s i) (q.1.1 i)
  rw [priced_iff,ex,ey]
  exact ⟨⟨f,q⟩,rfl⟩
end Directed.Potential
