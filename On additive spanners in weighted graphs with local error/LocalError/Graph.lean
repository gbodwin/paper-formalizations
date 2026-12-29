import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Weighted graph model. Every walk lives in the host graph. A subgraph
is a finite subset of its undirected edges. Finite distance tests use
actual witnesses, so disconnected pairs need no artificial large value. -/
noncomputable section
namespace LocalError
open SimpleGraph Finset
variable {V : Type}

structure Network (V : Type) where
  G : SimpleGraph V
  w : Sym2 V → ℝ
  pos : ∀ e, 0 < w e

namespace Network
variable {N : Network V} {s t x y : V} {H K : Finset (Sym2 V)} {r u : ℝ}

def cost (N : Network V) {s t : V} (p : N.G.Walk s t) : ℝ := (p.edges.map N.w).sum

def peak [DecidableEq V] (N : Network V) {s t : V} (p : N.G.Walk s t) : ℝ :=
  p.edges.toFinset.fold max 0 N.w

def Short (N : Network V) {s t : V} (p : N.G.Walk s t) : Prop :=
  ∀ q : N.G.Walk s t, N.cost p ≤ N.cost q

def Uses (H : Finset (Sym2 V)) (p : N.G.Walk s t) : Prop :=
  ∀ e ∈ p.edges, e ∈ H

def Route (N : Network V) (H : Finset (Sym2 V)) (s t : V) (r : ℝ) : Prop :=
  ∃ p : N.G.Walk s t, Uses H p ∧ N.cost p ≤ r

def Valid (N : Network V) (H : Finset (Sym2 V)) : Prop := ∀ e ∈ H, e ∈ N.G.edgeSet

def Spans [DecidableEq V] (N : Network V) (P : Finset (V × V)) (H : Finset (Sym2 V)) (c : ℝ) : Prop :=
  N.Valid H ∧ ∀ z ∈ P, ∀ p : N.G.Walk z.1 z.2, N.Short p →
    N.Route H z.1 z.2 (N.cost p + c * N.peak p)

def Additive (N : Network V) (P : Finset (V × V)) (H : Finset (Sym2 V)) (β : ℝ) : Prop :=
  N.Valid H ∧ ∀ z ∈ P, ∀ p : N.G.Walk z.1 z.2, N.Short p →
    N.Route H z.1 z.2 (N.cost p + β)

@[simp] theorem cost_nil : N.cost (Walk.nil : N.G.Walk s s) = 0 := by simp [cost]
@[simp] theorem cost_cons (a : N.G.Adj s x) (p : N.G.Walk x t) :
    N.cost (.cons a p) = N.w s(s,x) + N.cost p := by simp [cost]
@[simp] theorem cost_append (p : N.G.Walk s x) (q : N.G.Walk x t) :
    N.cost (p.append q) = N.cost p + N.cost q := by simp [cost]
@[simp] theorem cost_reverse (p : N.G.Walk s t) : N.cost p.reverse = N.cost p := by
  simp [cost]
theorem cost_nonneg (p : N.G.Walk s t) : 0 ≤ N.cost p := by
  induction p with
  | nil => simp
  | cons _ _ ih => rw [cost_cons]; exact add_nonneg (N.pos _).le ih

theorem peak_le [DecidableEq V] (p : N.G.Walk s t) : N.peak p ≤ N.cost p := by
  unfold peak
  rw [Finset.fold_max_le]
  refine ⟨cost_nonneg p, ?_⟩
  intro e he
  replace he := List.mem_toFinset.mp he
  induction p with
  | nil => simp at he
  | cons h p ih =>
    rw [cost_cons]
    rcases List.mem_cons.mp he with rfl | h'
    · exact le_add_of_nonneg_right (cost_nonneg _)
    · exact (ih h').trans (le_add_of_nonneg_left (N.pos _).le)

theorem peak_bound [DecidableEq V] (p : N.G.Walk s t) :
    0 ≤ N.peak p ∧ ∀ e ∈ p.edges, N.w e ≤ N.peak p := by
  have h : p.edges.toFinset.fold max 0 N.w ≤ N.peak p := le_rfl
  rw [Finset.fold_max_le] at h
  simpa using h

theorem Route.weaken (h : N.Route H s t r) (hr : r ≤ u) : N.Route H s t u := by
  obtain ⟨p,hp,hw⟩ := h
  exact ⟨p,hp,hw.trans hr⟩

theorem Route.mono (h : N.Route H s t r) (hsub : H ⊆ K) : N.Route K s t r := by
  obtain ⟨p,hp,hw⟩ := h
  exact ⟨p,fun e he => hsub (hp e he),hw⟩

theorem Route.symm (h : N.Route H s t r) : N.Route H t s r := by
  obtain ⟨p,hp,hw⟩ := h
  exact ⟨p.reverse,fun e he => hp e (by simpa using he),by simpa using hw⟩

theorem Route.trans (h : N.Route H s x r) (k : N.Route H x t u) :
    N.Route H s t (r + u) := by
  obtain ⟨p,hp,hw⟩ := h
  obtain ⟨q,hq,hw'⟩ := k
  refine ⟨p.append q,?_,by rw [cost_append]; exact add_le_add hw hw'⟩
  intro e he
  rw [Walk.edges_append,List.mem_append] at he
  exact he.elim (hp e) (hq e)

theorem refl (s : V) : N.Route H s s 0 := ⟨.nil,by simp [Uses],by simp⟩

theorem step (h : N.G.Adj s t) (he : s(s,t) ∈ H) : N.Route H s t (N.w s(s,t)) :=
  ⟨.cons h .nil,by simpa [Uses] using he,by simp⟩

theorem Valid.union [DecidableEq V] (h : N.Valid H) (k : N.Valid K) : N.Valid (H ∪ K) :=
  fun e he => (mem_union.mp he).elim (h e) (k e)

theorem Spans.stretch [DecidableEq V] {P : Finset (V × V)} {c : ℝ} (h : N.Spans P H c)
    (hc : 0 ≤ c) (z : V × V) (hz : z ∈ P) (p : N.G.Walk z.1 z.2) (hp : N.Short p) :
    N.Route H z.1 z.2 ((1+c)*N.cost p) := by
  apply (h.2 z hz p hp).weaken
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (peak_le _) hc)

theorem Short.left (p : N.G.Walk s x) (q : N.G.Walk x t) (h : N.Short (p.append q)) :
    N.Short p := by
  intro r
  simpa using h (r.append q)

theorem Short.right (p : N.G.Walk s x) (q : N.G.Walk x t) (h : N.Short (p.append q)) :
    N.Short q := by
  intro r
  simpa using h (p.append r)

theorem short_exists [Fintype V] [DecidableEq V] (p : N.G.Walk s t) : ∃ q : N.G.Walk s t, N.Short q := by
  classical
  obtain ⟨q,_,hq⟩ := exists_min_image (univ : Finset (N.G.Path s t))
    (fun a => N.cost a.val) ⟨p.toPath,mem_univ _⟩
  refine ⟨q.val,fun r => (hq r.toPath (mem_univ _)).trans ?_⟩
  change N.cost r.bypass ≤ N.cost r
  unfold cost
  have aux {a b : List (Sym2 V)} (hs : a.Sublist b) : (a.map N.w).sum ≤ (b.map N.w).sum := by
    induction hs with
    | slnil => exact le_rfl
    | cons e _ ih => simpa using ih.trans (le_add_of_nonneg_left (N.pos e).le)
    | cons_cons e _ ih => simpa using add_le_add (le_refl (N.w e)) ih
  exact aux r.edges_bypass_sublist_edges

end Network
end LocalError
