import UniqueShortestPaths.Reduced

/-! A replacement for the flow-space transfer in §4.3. Direction is retained
in each commodity. Reversing a commodity negates its incidence. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*}

def revArc : Equiv.Perm (Arc V) where
  toFun e := ⟨(e.val.2,e.val.1),Ne.symm e.property⟩
  invFun e := ⟨(e.val.2,e.val.1),Ne.symm e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem revArc_twice (e : Arc V) : revArc (revArc e) = e := rfl

def rev : Vector V →ₗ[ℝ] Vector V where
  toFun x e := x (revArc e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rev_rev (x : Vector V) : rev (rev x) = x := rfl
@[simp] theorem rev_edge (a b : V) : rev (edge a b) = edge b a := by
  funext e
  change edge a b (revArc e) = _
  simp [edge_apply,revArc,Prod.ext_iff,and_comm]

def und : Vector V →ₗ[ℝ] Vector V := LinearMap.id + rev
theorem und_eq (x : Vector V) : und x = x + rev x := rfl
@[simp] theorem rev_und (x : Vector V) : rev (und x) = und x := by
  rw [und_eq,map_add,rev_rev,add_comm]

namespace Path
def snoc (a : V) : Path V → Path V
  | last x => step x (last a)
  | step x p => step x (snoc a p)

def reverse : Path V → Path V
  | last a => last a
  | step a p => p.reverse.snoc a

@[simp] theorem source_snoc (a : V) (p : Path V) : (p.snoc a).source = p.source := by
  cases p <;> rfl
@[simp] theorem target_snoc (a : V) (p : Path V) : (p.snoc a).target = a := by
  induction p <;> simp_all [snoc,target]
@[simp] theorem nodes_snoc (a : V) (p : Path V) : (p.snoc a).nodes = p.nodes ++ [a] := by
  induction p <;> simp_all [snoc,nodes]
@[simp] theorem flow_snoc (a : V) (p : Path V) :
    (p.snoc a).flow = p.flow + edge p.target a := by
  induction p <;> simp_all [snoc,flow,target,add_assoc]; rfl
@[simp] theorem proper_snoc (a : V) (p : Path V) :
    (p.snoc a).Proper ↔ p.Proper ∧ p.target ≠ a := by
  induction p <;> simp_all [snoc,Proper,target,and_assoc]; rfl

@[simp] theorem source_reverse (p : Path V) : p.reverse.source = p.target := by
  induction p <;> simp_all [reverse,target]; rfl
@[simp] theorem target_reverse (p : Path V) : p.reverse.target = p.source := by
  cases p <;> simp [reverse,source,target]
@[simp] theorem nodes_reverse (p : Path V) : p.reverse.nodes = p.nodes.reverse := by
  induction p <;> simp_all [reverse,nodes]
@[simp] theorem reverse_reverse (p : Path V) : p.reverse.reverse = p :=
  nodes_inj (by simp)
@[simp] theorem flow_reverse (p : Path V) : p.reverse.flow = rev p.flow := by
  induction p <;> simp_all [reverse,flow,add_comm]
@[simp] theorem ends_reverse (p : Path V) : p.reverse.ends = rev p.ends := by
  simp [ends]
@[simp] theorem boundary_reverse (p : Path V) : p.reverse.boundary = rev p.boundary := by
  simp [boundary]
@[simp] theorem proper_reverse (p : Path V) : p.reverse.Proper ↔ p.Proper := by
  induction p <;> simp_all [reverse,Proper,ne_comm,and_comm]
@[simp] theorem simple_reverse (p : Path V) : p.reverse.Simple ↔ p.Simple := by
  simp [Simple]

theorem walk_reverse {E : Set (Arc V)} (he : ∀ e, e ∈ E → revArc e ∈ E)
    {p : Path V} (h : p.Walk E) : p.reverse.Walk E := by
  refine ⟨(proper_reverse _).mpr h.1,fun e h' => ?_⟩
  rw [flow_reverse] at h'
  exact he (revArc e) (h.2 _ h')

end Path

variable [Fintype V]

theorem rev_dot (x y : Vector V) : rev x ⬝ᵥ y = x ⬝ᵥ rev y :=
  Equiv.sum_comp revArc (fun e => x e * rev y e)

theorem und_dot (x y : Vector V) : und x ⬝ᵥ y = x ⬝ᵥ und y := by
  rw [und_eq,und_eq,add_dotProduct,rev_dot,dotProduct_add]

theorem incidence_rev (x : Vector V) : incidence (rev x) = -incidence x := by
  change (∑ e : Arc V, x (revArc e) • (unitV e.val.2 - unitV e.val.1)) =
    -(∑ e : Arc V, x e • (unitV e.val.2 - unitV e.val.1))
  rw [← sum_neg_distrib]
  refine (sum_congr rfl (fun e _ => ?_)).trans (Equiv.sum_comp revArc
    (fun e => -(x e • (unitV e.val.2 - unitV e.val.1))))
  change x (revArc e) • (unitV e.val.2 - unitV e.val.1) =
    -(x (revArc e) • (unitV e.val.1 - unitV e.val.2))
  rw [← smul_neg,neg_sub]

def UndirectedStrong (P : I → Path V) := ∃ (E : Set (Arc V)) (w : Vector V),
  (∀ e, e ∈ E → revArc e ∈ E) ∧ rev w = w ∧ Realizes P E w

def both (P : I → Path V) : Bool × I → Path V
  | (false,i) => P i
  | (true,i) => (P i).reverse

theorem Path.Optimal.reverse {E : Set (Arc V)} {w : Vector V} {p : Path V}
    (he : ∀ e, e ∈ E → revArc e ∈ E) (hw : rev w = w) (hp : p.Optimal E w) :
    p.reverse.Optimal E w := by
  refine ⟨Path.walk_reverse he hp.1,fun q hq hs ht hn => ?_⟩
  have h := hp.2 q.reverse (Path.walk_reverse he hq) (by simpa using ht)
    (by simpa using hs) (fun e => hn (by rw [← e,Path.reverse_reverse]))
  simpa only [Path.cost_flow,Path.flow_reverse,rev_dot,hw] using h

/-- Corollary 1.15, using the symmetric part of the metric on a common host.
Both possible orientations of every walk are tested. -/
theorem corollary_1_15 (P : I → Path V) : UndirectedStrong P ↔ Strong (both P) := by
  constructor
  · rintro ⟨E,w,he,hw,h⟩
    refine ⟨E,w,?_⟩
    rintro ⟨_|_,i⟩
    · exact h i
    · exact Path.Optimal.reverse he hw (p := P i) (h i)
  · rintro ⟨E,w,h⟩
    let D : Set (Arc V) := {e | e ∈ E ∧ revArc e ∈ E}
    have hd (e : Arc V) (h : e ∈ D) : revArc e ∈ D := ⟨h.2,h.1⟩
    refine ⟨D,und w,hd,rev_und w,fun i => ?_⟩
    have hf : (P i).Optimal E w := h (false,i)
    have hb : (P i).reverse.Optimal E w := h (true,i)
    refine ⟨⟨hf.1.1,fun e he => ⟨hf.1.2 e he,hb.1.2 (revArc e) ?_⟩⟩,?_⟩
    · rw [Path.flow_reverse]; exact he
    intro q hq hs ht hn
    have hqr := Path.walk_reverse hd hq
    have h1 := hf.2 q ⟨hq.1,fun e he => (hq.2 e he).1⟩ hs ht hn
    have h2 := hb.2 q.reverse ⟨hqr.1,fun e he => (hqr.2 e he).1⟩
      (by simpa using ht) (by simpa using hs)
      (fun e => hn (by simpa using congrArg Path.reverse e))
    simp only [Path.cost_flow,Path.flow_reverse,rev_dot] at h1 h2
    simp only [Path.cost_flow,und_eq,dotProduct_add]
    exact add_lt_add h1 h2

end UniqueShortestPaths
