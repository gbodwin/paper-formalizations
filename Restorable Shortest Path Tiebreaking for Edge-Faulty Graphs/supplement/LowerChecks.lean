import RestorableShortestPaths.DirectedOverlay
import Mathlib.Basic.Real.Basic

/- External consumers of the full lower construction. No finite-tree
auxiliary definition or proof is copied from the earlier audit. -/
namespace IndependentAudit.LowerModels
open RestorableShortestPaths DirectedLayer AppendixTree AppendixTree.Lower

variable {V : Type} [Fintype V] {G : Graph V} {h : V → Nat} {f : Nat} {π : Family V}

def InDigraph (G : Graph V) (h : V → Nat) (a : Arc V) : Prop :=
  G.adj a.1 a.2 ∧ Up h a

def DirectedWalk (G : Graph V) (h : V → Nat) (F : Finset (Arc V)) (s t : V) (p : Route V) :=
  Walk G s t p ∧ ∀ a ∈ p, InDigraph G h a ∧ a ∉ F

omit [Fintype V] in
theorem path_iff (G : Graph V) (h : V → Nat) (F : Finset (Arc V)) (s t : V) (p : Route V) :
    DirectedWalk G h F s t p ↔ DirectedLayer.Path G h F.toList s t p := by
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨hw,fun a ha => (hm a ha).1.2,fun a ha hF => (hm a ha).2 (Finset.mem_toList.mp hF)⟩
  · rintro ⟨hw,hu,hf⟩
    exact ⟨hw,fun a ha => ⟨⟨hw.mem_adj ha,hu a ha⟩,fun hm => hf a ha (Finset.mem_toList.mpr hm)⟩⟩

theorem setDistances (hp : Properties G h f π) (gr : Graded G h) (S : Finset V)
    (F : Finset (Arc V)) (hv : ∀ a ∈ F, InDigraph G h a) (hb : F.card ≤ f)
    (s t : V) (hs : s ∈ S) :
    let A := arcs G h f π S
    let p := π F.toList s t
    (∀ q, DirectedWalk G h F s t q →
      DirectedWalk G h F s t p ∧ Simple t p ∧ p.length = q.length ∧
      (∀ a ∈ p, a ∈ A ∧ a.swap ∉ A)) ∧
    ((¬ ∃ q, DirectedWalk G h F s t q) → p = []) ∧
    ∀ L : Route V, L.length ≤ f → (∀ a, a ∈ L ↔ a ∈ F) → π L s t = p := by
  intro A p
  have leg : Legal G h F.toList :=
    ⟨fun a ha => (hv a (Finset.mem_toList.mp ha)).1,fun a ha => (hv a (Finset.mem_toList.mp ha)).2⟩
  have bound : F.toList.length ≤ f := by simpa
  refine ⟨?_,?_,?_⟩
  · intro q hq
    have hq' := (path_iff ..).mp hq
    have hj : Joined G h F.toList s t := ⟨q,hq'⟩
    have hpath : DirectedLayer.Path G h F.toList s t p := (hp.hit leg bound hj).1
    have len := (increasing_iff gr hpath.1).mp hpath.2.1
    have len' := (increasing_iff gr hq'.1).mp hq'.2.1
    have short : Shortest G s t p := ⟨hpath.1,fun r hr => by have := level_bound gr hr; omega⟩
    refine ⟨(path_iff ..).mpr hpath,short.simple,by omega,?_⟩
    intro a ha
    exact ⟨mem_arcs.mpr ⟨s,hs,t,F.toList,leg,bound,hj,ha⟩,fun hm =>
      nonswap (hpath.2.1 _ ha) ((preserves hp S).1 _ hm).2⟩
  · intro hnone
    exact hp.miss leg bound (fun ⟨q,hq⟩ => hnone ⟨q,(path_iff ..).mpr hq⟩)
  · intro L hL hm
    have lv : Legal G h L :=
      ⟨fun a ha => (hv a ((hm a).mp ha)).1,fun a ha => (hv a ((hm a).mp ha)).2⟩
    exact congrFun (congrFun (hp.ext lv leg hL bound (fun a => (hm a).trans Finset.mem_toList.symm)) s) t

def Big (f n σ e : Nat) := n^(2*2^f-1) * σ ≤ (4*(f+1)*e)^(2^f)

theorem real_scale (f n σ M : Nat) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxn : x ^ (2 ^ f : Nat) = (n : ℝ) ^ (2 * 2 ^ f - 1 : Nat))
    (hys : y ^ (2 ^ f : Nat) = (σ : ℝ)) :
    Big f n σ M ↔ x * y ≤ ((4 * (f+1) * M : Nat) : ℝ) := by
  rw [← pow_le_pow_iff_left₀ (mul_nonneg hx hy) (Nat.cast_nonneg _)
    (Nat.pow_pos (a := 2) (n := f) (by decide)).ne']
  rw [mul_pow,hxn,hys]
  unfold Big
  rw [← Nat.cast_le (α := ℝ) (m := n^(2*2^f-1) * σ)]
  simp only [Nat.cast_mul,Nat.cast_pow]

def Witness [DecidableEq V] (G : Graph V) (h : V → Nat) (S : Finset V) (f : Nat) : Prop := by
  classical
  exact Graded G h ∧ ∃ ρ π,
    RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧ SetIndexed G f ρ ∧
    (∀ F, Valid G F → F.length ≤ f → Symmetric (G.without F) (ρ F)) ∧
    Properties G h f π ∧
    let H := graphOf (overlay G ρ f S)
    let A := arcs G h f π S
    Preserver G H S Finset.univ f ∧ Preserves G h f S A ∧
    Counting.Size f (Fintype.card V) S.card (edges H).card ∧
    Big f (Fintype.card V) S.card (edges H).card ∧
    Big f (Fintype.card V) S.card A.card

theorem cofinal (f σ N : Nat) :
    ∃ (V : Type) (_inst : Fintype V) (_de : DecidableEq V) (G : Graph V) (h : V → Nat) (S : Finset V),
      N ≤ Fintype.card V ∧ S.card = σ ∧ Witness G h S f := by
  classical
  let τ := max 1 σ
  obtain ⟨t,ht,hn⟩ := unbounded_sizes (σ := τ) (Nat.le_max_left ..) f N
  let ds := widths t f
  let χ := τ*(f+1)*t^(2^f)
  let V := Point ds τ χ
  let G := graph ds τ χ
  let T := sources τ χ (firstLeaf (t := t) (by omega) f)
  obtain ⟨_,_,hc,ρ,hr,hs,hcons,hi,hy,hpres,hbig⟩ := theorem27_undirected τ f t ht
  obtain ⟨_,_,_,π,hp,hdir,hbig'⟩ := theorem27_directed τ f t ht
  have hg : Graded G level := fun he => step_level he
  by_cases hz : σ = 0
  · refine ⟨V,inferInstance,inferInstance,G,level,∅,hn,by simp [hz],hg,ρ,π,hr,hs,hcons,hi,hy,hp,
      sourcewise hr hcons ∅,preserves hp ∅,(theorem26 hr hs hcons hi ∅).2,?_,?_⟩
    all_goals simp [Big]
  · have he : τ = σ := by unfold τ; omega
    have eq : T.card = τ := hc
    refine ⟨V,inferInstance,inferInstance,G,level,T,hn,eq.trans he,hg,ρ,π,hr,hs,hcons,hi,hy,hp,
      hpres,hdir,(theorem26 hr hs hcons hi T).2,?_,?_⟩
    · rw [eq]
      exact hbig
    · rw [eq]
      exact hbig'

#print axioms setDistances
#print axioms cofinal
#print axioms real_scale
end IndependentAudit.LowerModels
