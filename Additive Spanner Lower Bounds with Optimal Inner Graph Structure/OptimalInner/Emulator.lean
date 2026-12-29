import OptimalInner.Biclique
import Mathlib.Basic.Real.Basic

/-! Definition 1.4 in walk form. A graph has a finite type of undirected
edge identifiers, each usable in either direction with the same real weight.
Parallel edges are permitted. Each route records its support separately
from the cost of its traversals, including repetitions. -/
namespace OptimalInner

structure Weighted (V E : Type) where
  left : E → V
  right : E → V
  cost : E → ℝ

namespace Weighted
variable {V E : Type} [DecidableEq E]

inductive Route (H : Weighted V E) : V → V → ℝ → Finset E → Prop where
  | nil (x) : Route H x x 0 ∅
  | forward (e : E) {y w s} : Route H (H.right e) y w s →
      Route H (H.left e) y (H.cost e+w) (insert e s)
  | backward (e : E) {y w s} : Route H (H.left e) y w s →
      Route H (H.right e) y (H.cost e+w) (insert e s)

def Noncontracting (H : Weighted V E) (G : V → V → Prop) :=
  ∀ x y w s, H.Route x y w s → ∃ n : ℕ, (n : ℝ) ≤ w ∧ Travel G x y n

def Upper (H : Weighted V E) (G : V → V → Prop) (δ : ℝ) :=
  ∀ x y n, Travel G x y n → ∃ w s, H.Route x y w s ∧ w ≤ (n : ℝ)+δ

theorem edge_bound {H : Weighted V E} {G : V → V → Prop} (lower : H.Noncontracting G)
    (e : E) : ∃ n : ℕ, (n : ℝ) ≤ H.cost e ∧ Travel G (H.left e) (H.right e) n := by
  simpa using lower _ _ _ _ (.forward e (.nil _))

end Weighted

namespace Pipe
variable {V K E : Type} [DecidableEq E] [DecidableEq K]
variable {H : Weighted (Point V) E} {B : Bundle V} {F : V → V → K → Prop}

/-- A single expansion per undirected emulator edge. Shortest paths
are unnecessary, as the only requirement is cost domination. -/
theorem expansions
    (lower : H.Noncontracting (B.Edge (fun x y => ∃ k, F x y k))) :
    ∃ table : E → Finset K, ∀ e, ∃ n : ℕ, (n : ℝ) ≤ H.cost e ∧
      Log B F (H.left e) (H.right e) n (table e) := by
  have per (e : E) : ∃ s, ∃ n : ℕ, (n : ℝ) ≤ H.cost e ∧
      Log B F (H.left e) (H.right e) n s := by
    obtain ⟨n,le,t⟩ := Weighted.edge_bound lower e
    obtain ⟨s,log⟩ := Log.of_travel t
    exact ⟨s,n,le,log⟩
  exact ⟨fun e => Classical.choose (per e),fun e => Classical.choose_spec (per e)⟩

theorem expand_route (sym : ∀ x y k, F x y k → F y x k)
    {table : E → Finset K}
    (each : ∀ e, ∃ n : ℕ, (n : ℝ) ≤ H.cost e ∧
      Log B F (H.left e) (H.right e) n (table e))
    {x y : Point V} {w : ℝ} {s : Finset E} (route : H.Route x y w s) :
    ∃ n : ℕ, (n : ℝ) ≤ w ∧ Log B F x y n (s.biUnion table) := by
  induction route with
  | nil => exact ⟨0,by simp,by simp; exact .nil _⟩
  | forward e _ ih =>
    obtain ⟨n,le,u⟩ := each e
    obtain ⟨m,le',v⟩ := ih
    rw [Finset.biUnion_insert]
    exact ⟨n+m,by rw [Nat.cast_add]; exact add_le_add le le',u.join v⟩
  | backward e _ ih =>
    obtain ⟨n,le,u⟩ := each e
    obtain ⟨m,le',v⟩ := ih
    rw [Finset.biUnion_insert]
    exact ⟨n+m,by rw [Nat.cast_add]; exact add_le_add le le',(u.reverse sym).join v⟩

end Pipe
end OptimalInner

/-! Lemma 5.4. Expand every used edge on the selected emulator routes.
There is no assumption that its endpoints lie on a critical path. -/
namespace OptimalInner.Clique
open Outer Pipe

variable {a r : ℤ} {ψ δ : ℕ}
variable {E : Type} [DecidableEq E] [Fintype E]

theorem lemma_5_4 (hp : 0 < ψ) (hr : 4 ≤ r) (ha : 8*r ≤ a)
    (slack : 32*r*δ ≤ a) (small : δ < ψ)
    (H : Weighted (Point End) E)
    (few : 32*Fintype.card E < (family a r (dirs r)).card)
    (lower : H.Noncontracting (Adj a r hp)) :
    ¬ H.Upper (Adj a r hp) δ := by
  intro upper
  let paths := family a r (dirs r)
  have rp : 0 < r := by omega
  have ap : 0 < a := by omega
  have large : 8*r ≤ a := by omega
  obtain ⟨table,each⟩ := Pipe.expansions (B := bundle a r hp) (F := Fee a r) lower
  have choices (d : Label) : ∃ z : Finset E × ℕ, d ∈ paths →
      Log (bundle a r hp) (Fee a r) (.inl (start d)) (.inl (stop a r d)) z.2
        (z.1.biUnion table) ∧ z.2 ≤ ψ*steps a r d + (demand a r d).card + δ := by
    by_cases hd : d ∈ paths
    · obtain ⟨w,s,route,le⟩ := upper _ _ _ (lift_path hp rp large hd)
      obtain ⟨n,bound,logged⟩ :=
        expand_route (F := Fee a r) (B := bundle a r hp) (table := table) (fun _ _ _ h => fee_symm h) each route
      have cost : n ≤ ψ*steps a r d + (demand a r d).card + δ := by
        exact_mod_cast (bound.trans le)
      exact ⟨(s,n),fun _ => ⟨logged,cost⟩⟩
    · exact ⟨(∅,0),fun h => (hd h).elim⟩
  let z := fun d => Classical.choose (choices d)
  let R : Expansion.Routes paths (Finset.univ : Finset E) Key :=
    { route := fun d => (z d).1
      critical := demand a r
      expand := table
      steps := steps a r
      len := fun d => (z d).2
      valid := fun _ _ => Finset.subset_univ _
      disjoint := claim_5_1 rp large (valid_dirs r)
      size := fun _ h => (claim_5_2 rp large (valid_dirs r) h).1 }
  have spec (d : Label) (hd : d ∈ paths) :
      Log (bundle a r hp) (Fee a r) (.inl (start d)) (.inl (stop a r d))
        (R.len d) (R.visited d) ∧
      R.len d ≤ ψ*R.steps d + (R.critical d).card + δ :=
    Classical.choose_spec (choices d) hd
  have steps_eq := (theorem_4_1 hr large).1.lengths
  have hh : 32*r.toNat*δ ≤ a.toNat := by
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg rp.le,
      Int.toNat_of_nonneg ap.le]
    exact slack
  have lo : ∀ d ∈ paths, a.toNat ≤ 4*r.toNat*R.steps d := by
    intro d hd
    change a.toNat ≤ 4*r.toNat*steps a r d
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg rp.le,
      Int.toNat_of_nonneg ap.le]
    exact (steps_eq d hd).1
  have hi : ∀ d ∈ paths, r.toNat*R.steps d ≤ 4*a.toNat := by
    intro d hd
    change r.toNat*steps a r d ≤ 4*a.toNat
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg rp.le,
      Int.toNat_of_nonneg ap.le]
    exact (steps_eq d hd).2
  obtain ⟨d,hd,expensive⟩ := R.budget (by omega : 0 < a.toNat) (by omega)
    hh small (by rwa [Finset.card_univ]) lo hi
    (fun d hd => contraction_budget rp large hd (spec d hd).1)
    (fun d hd => contraction_detour (hp := hp) rp large hd
      (Log.restrict (spec d hd).1 (Finset.Subset.refl _)))
  exact (not_lt_of_ge (spec d hd).2) expensive

end OptimalInner.Clique

namespace OptimalInner

/-- An undirected graph presented by a finite vertex set, with labels
outside that set excluded by the endpoint property. The relation is simple. -/
structure Graph (V : Type) where
  nodes : Finset V
  adj : V → V → Prop
  symm : ∀ x y, adj x y → adj y x
  loopless : ∀ x, ¬adj x x
  endpoints : ∀ x y, adj x y → x ∈ nodes ∧ y ∈ nodes

namespace Clique
open Outer Pipe

variable {a r : ℤ} {ψ : ℕ} {hp : 0 < ψ}

def bases (a r : ℤ) := vertices a r ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 r)

theorem base_size (hr : 4 ≤ r) (ha : 8*r ≤ a) :
    ((bases a r).card : ℤ) = 4*a^3*r^2 := by
  simp only [bases,Finset.card_product,Finset.card_univ,Fintype.card_bool,
    Int.card_Icc,Nat.cast_mul,Nat.cast_ofNat,vertices_exact hr ha]
  rw [show (((r+1-1).toNat : ℕ) : ℤ) = r by omega]
  ring

theorem terminal_mem (hr : 0 < r) (ha : 8*r ≤ a) {e : Arc}
    (he : e ∈ arcs a r (dirs r)) : out e ∈ bases a r ∧ into e ∈ bases a r := by
  obtain ⟨u,v,w⟩ := arc_info hr ha (valid_dirs r) he
  have p : e.2 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr
    ⟨by have := w.1; omega,w.2⟩
  exact ⟨Finset.mem_product.mpr ⟨u,Finset.mem_product.mpr ⟨Finset.mem_univ _,p⟩⟩,
    Finset.mem_product.mpr ⟨v,Finset.mem_product.mpr ⟨Finset.mem_univ _,p⟩⟩⟩

theorem fee_mem (hr : 0 < r) (ha : 8*r ≤ a) {x y : End} {k : Key} (h : Fee a r x y k) :
    x ∈ bases a r ∧ y ∈ bases a r := by
  obtain ⟨⟨d,hd,mem⟩,e⟩ := h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
  have hi' := Finset.mem_range.mp hi
  have u := (terminal_mem hr ha (arc_iff.mpr ⟨d,hd,i,by omega,rfl⟩)).2
  have v := (terminal_mem hr ha (arc_iff.mpr ⟨d,hd,i+1,by omega,rfl⟩)).1
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨u,v⟩
  · exact ⟨v,u⟩

noncomputable def graph (hr : 0 < r) (ha : 8*r ≤ a) (hp : 0 < ψ) : Graph (Point End) where
  nodes := (bundle a r hp).nodes (bases a r)
  adj := Adj a r hp
  symm := by
    rintro x y (link | ⟨u,v,rfl,rfl,k,e⟩)
    · exact Or.inl ((bundle a r hp).link_symm link)
    · exact Or.inr ⟨_,_,rfl,rfl,k,fee_symm e⟩
  loopless := by
    apply (bundle a r hp).loopless
    · intro e _
      simp [bundle,out,into]
    · rintro u ⟨k,-,eq⟩
      rcases eq with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp at h
  endpoints := by
    intro x y edge
    exact (bundle a r hp).endpoints (R := fun u v => ∃ k, Fee a r u v k)
      (fun _ he => terminal_mem hr ha he)
      (by rintro u v ⟨k,h⟩; exact fee_mem hr ha h) edge

theorem graph_order (hr : 4 ≤ r) (ha : 8*r ≤ a) (hp : 0 < ψ) :
    ((graph (by omega : 0 < r) ha hp).nodes.card : ℤ) =
      4*a^3*r^2 + ((undirected a r (dirs r)).card : ℤ)*(ψ-1 : ℤ) := by
  change (((bundle a r hp).nodes (bases a r)).card : ℤ) = _
  rw [Bundle.count,Nat.cast_add,base_size hr ha,Nat.cast_mul,
    count_undirected (by omega) ha (valid_dirs r)]
  change 4*a^3*r^2 + ((arcs a r (dirs r)).card : ℤ) * ((ψ-1 : ℕ) : ℤ) = _
  rw [Nat.cast_sub hp,Nat.cast_one]

end Clique
end OptimalInner
