import Paths
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace BBW

variable {V : Type} {E : V → V → Prop} {x y : V}
abbrev Weight (V : Type) := V → V → ℝ
def Positive (E : V → V → Prop) (w : Weight V) : Prop :=
  ∀ ⦃u v⦄, E u v → 0 < w u v

def Least (E : V → V → Prop) (w : Weight V) (m : ℝ) : Prop :=
  (∃ u v, E u v ∧ w u v = m) ∧ ∀ ⦃u v⦄, E u v → m ≤ w u v

def Greatest (E : V → V → Prop) (w : Weight V) (M : ℝ) : Prop :=
  (∃ u v, E u v ∧ w u v = M) ∧ ∀ ⦃u v⦄, E u v → w u v ≤ M

/-- Definition 1.1. The relation is empty on edgeless graphs. -/
def Aspect (E : V → V → Prop) (w : Weight V) (r : ℝ) : Prop :=
  Positive E w ∧ ∃ m M, Least E w m ∧ Greatest E w M ∧ r = M / m

theorem extrema [Fintype V] (hne : ∃ u v, E u v) (w : Weight V) :
    (∃ m, Least E w m) ∧ (∃ M, Greatest E w M) := by
  classical
  let es := Finset.univ.filter fun e : V × V => E e.1 e.2
  have mem (u v : V) : (u,v) ∈ es ↔ E u v := by simp [es]
  obtain ⟨a,b,e⟩ := hne
  have ne : es.Nonempty := ⟨(a,b), (mem a b).mpr e⟩
  obtain ⟨⟨i,j⟩,hi,hlo⟩ := es.exists_max_image (fun p => -w p.1 p.2) ne
  obtain ⟨⟨k,l⟩,hk,hhi⟩ := es.exists_max_image (fun p => w p.1 p.2) ne
  exact ⟨⟨w i j, ⟨i,j,(mem i j).mp hi,rfl⟩,
    fun u v h => neg_le_neg_iff.mp (hlo (u,v) ((mem u v).mpr h))⟩,
    ⟨w k l, ⟨k,l,(mem k l).mp hk,rfl⟩,
    fun u v h => hhi (u,v) ((mem u v).mpr h)⟩⟩

theorem aspect_exists [Fintype V] (hne : ∃ u v, E u v) {w : Weight V}
    (hp : Positive E w) : ∃ r, Aspect E w r := by
  obtain ⟨⟨m,hm⟩,⟨M,hM⟩⟩ := extrema hne w
  exact ⟨_,hp,m,M,hm,hM,rfl⟩

def Shortest (w : Weight V) (p : Path E x y) : Prop :=
  ∀ q : Path E x y, p.val.cost w ≤ q.val.cost w

/-- Definition 1.2. Every H minimizer, even in case of ties. -/
def Preserves (E : V → V → Prop) (g h : Weight V) : Prop :=
  ∀ ⦃u v⦄ (p : Path E u v), Shortest h p → Shortest g p

/-- No distance convention needed for unreachable endpoints. -/
def Approx (α : ℝ) (w : Weight V) (p : Path E x y) : Prop :=
  ∀ q : Path E x y, p.val.cost w ≤ α * q.val.cost w

def OneSided (E : V → V → Prop) (g h : Weight V) (α : ℝ) : Prop :=
  ∀ ⦃u v⦄ (p : Path E u v), Shortest h p → Approx α g p

def TwoSided (E : V → V → Prop) (g h : Weight V) (aH aG : ℝ) : Prop :=
  ∀ ⦃u v⦄ (p : Path E u v), Approx aH h p → Approx aG g p

theorem approx_one (w : Weight V) (p : Path E x y) :
    Approx 1 w p ↔ Shortest w p := by simp [Approx,Shortest]

theorem shortest_exists [Fintype V] (w : Weight V) (p : Path E x y) :
    ∃ q : Path E x y, Shortest w q := by
  classical
  let enc (q : Path E x y) : {l : List V // l.Nodup} := ⟨q.val.nodes,q.property⟩
  have hinj : Function.Injective enc :=
    fun _ _ h => Subtype.ext (Walk.ext _ _ (congrArg Subtype.val h))
  let : Fintype (Path E x y) := Fintype.ofInjective enc hinj
  obtain ⟨q,_,hq⟩ := Finset.univ.exists_max_image
    (fun r : Path E x y => -r.val.cost w) ⟨p,Finset.mem_univ p⟩
  exact ⟨q,fun r => neg_le_neg_iff.mp (hq r (Finset.mem_univ r))⟩

theorem approx_iff_distance {α : ℝ} (ha : 0 ≤ α) {w : Weight V}
    (p q : Path E x y) (hq : Shortest w q) :
    Approx α w p ↔ p.val.cost w ≤ α * q.val.cost w :=
  ⟨fun h => h q,fun h r => le_trans h (mul_le_mul_of_nonneg_left (hq r) ha)⟩

end BBW
