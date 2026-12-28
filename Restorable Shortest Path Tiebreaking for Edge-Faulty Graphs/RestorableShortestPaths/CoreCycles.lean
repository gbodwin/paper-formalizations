import RestorableShortestPaths.CoreRestore

/-!
# Bridging simple paths and walks

Definition 18 can be read as minimizing over simple paths. Positive *arc*
weights are not assumed there. The one-edge shortest paths force positive
cycle costs even in this reading. Erasing cycles then proves Theorem 19
without strengthening the minimization domain in its hypotheses.
-/

namespace RestorableShortestPaths

open Lean.Grind Std

universe u w

variable {V : Type u} {W : Type w} {G : Graph V} {s t x y : V}
  {p q : Route V} {π : Scheme V} {ρ : Family V} {f : Nat}

theorem Simple.split (hs : Simple t (p ++ q)) (hw : Walk G x t q) :
    Simple x p ∧ Simple t q := by
  unfold Simple vertices at hs
  rw [List.map_append,List.append_assoc] at hs
  exact ⟨hs.sublist ((List.append_sublist_append_left _).mpr
    (List.singleton_sublist.mpr hw.start_mem)),(List.nodup_append.mp hs).2.1⟩

theorem Shortest.adjacent (h : Shortest G s t p) (ha : G.adj s t) : p = [(s,t)] := by
  have hl := h.min _ (.single ha)
  have hw := h.walk
  cases hw with
  | nil => exact False.elim (G.loopless ha)
  | @cons s v t p _ hw =>
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_cons, List.length_nil] at hl
      omega)
    subst p
    rw [hw.nil_eq]

variable [AddCommMonoid W] [LE W]
  {wgt : Arc V → W} {δ : Arc V → W} {base : W}

structure SimpleOpt (G : Graph V) (wgt : Arc V → W) (s t : V) (p : Route V) : Prop where
  shortest : Shortest G s t p
  min : ∀ q, Walk G s t q → Simple t q → cost wgt p ≤ cost wgt q
  unique : ∀ q, Walk G s t q → Simple t q → cost wgt q ≤ cost wgt p → q = p

structure SimpleGenerated (G : Graph V) (wgt : Arc V → W) (π : Scheme V) : Prop where
  hit : ∀ {s t}, Reach G s t → SimpleOpt G wgt s t (π s t)
  miss : ∀ {s t}, ¬ Reach G s t → π s t = []

def SimpleGenerates (G : Graph V) (f : Nat) (wgt : Arc V → W) (ρ : Family V) : Prop :=
  ∀ F, Valid G F → F.length ≤ f → SimpleGenerated (G.without F) wgt (ρ F)

variable [LT W]

/-- Includes the two-traversal cycle consisting of an edge and its reverse. -/
def PositiveCycles (G : Graph V) (wgt : Arc V → W) : Prop :=
  ∀ {x y p}, G.adj x y → Walk G y x p → Simple x p → 0 < wgt (x,y) + cost wgt p

variable [IsPreorder W] [LawfulOrderLT W] [OrderedAdd W]

theorem Walk.erase (h : Walk G s t p) (hpos : PositiveCycles G wgt) :
    ∃ q, Walk G s t q ∧ Simple t q ∧ cost wgt q ≤ cost wgt p ∧
      (cost wgt p ≤ cost wgt q → q = p) := by
  induction h with
  | nil => exact ⟨[],.nil _,by simp [Simple,vertices],le_refl _,fun _ => rfl⟩
  | @cons s v t p hadj hw ih =>
    obtain ⟨q,hq,hs,hmin,heq⟩ := ih
    have hle := OrderedAdd.add_le_right (wgt (s,v)) hmin
    by_cases hmem : s ∈ vertices t q
    · obtain ⟨a,b,rfl,ha,hb⟩ := hq.cutVertex hmem
      have hsplit := hs.split hb
      have hgt := OrderedAdd.add_lt_left (hpos hadj ha hsplit.1) (cost wgt b)
      rw [AddCommMonoid.zero_add, AddCommMonoid.add_assoc, ← cost_append] at hgt
      have hlt := Preorder.lt_of_lt_of_le hgt hle
      exact ⟨b,hb,hsplit.2,le_of_lt hlt,fun hm => False.elim (not_le_of_gt hlt hm)⟩
    · refine ⟨(s,v)::q,.cons hadj hq,List.nodup_cons.mpr ⟨hmem,hs⟩,hle,?_⟩
      intro hrev
      rw [cost_cons,cost_cons] at hrev
      rw [heq ((OrderedAdd.add_le_right_iff _).mpr hrev)]

theorem SimpleOpt.toOpt (h : SimpleOpt G wgt s t p) (hpos : PositiveCycles G wgt) :
    Opt G wgt s t p := by
  refine ⟨h.shortest,?_,?_⟩
  · intro q hq
    obtain ⟨r,hr,hs,hle,_⟩ := hq.erase hpos
    exact le_trans (h.min r hr hs) hle
  · intro q hq hle
    obtain ⟨r,hr,hs,hle',heq⟩ := hq.erase hpos
    have hrp := h.unique r hr hs (le_trans hle' hle)
    exact (heq (le_trans hle (h.min r hr hs))).symm.trans hrp

/-- One direct edge is forced by hop preservation. Its reverse is therefore
no heavier than the remainder of a simple cycle in the opposite direction. -/
theorem SimpleGenerated.positiveCycles (h : SimpleGenerated G (perturbed base δ) π)
    (ha : Antisymmetric G δ) (hb : 0 < base) : PositiveCycles G (perturbed base δ) := by
  intro x y p hadj hw hs
  have hh := h.hit hw.reach
  have hle := hh.min p hw hs
  rw [hh.shortest.adjacent (G.symm hadj),cost_single] at hle
  apply Preorder.lt_of_lt_of_le _ (OrderedAdd.add_le_right _ hle)
  unfold perturbed
  have hzero := ha hadj
  rw [AddCommMonoid.add_assoc,← AddCommMonoid.add_assoc (δ (x,y)),
      AddCommMonoid.add_comm (δ (x,y)) base,AddCommMonoid.add_assoc base (δ (x,y)),
      hzero,AddCommMonoid.add_zero]
  have hlt := OrderedAdd.add_lt_add hb hb
  rw [AddCommMonoid.add_zero] at hlt
  exact hlt

theorem SimpleGenerates.toGenerates (h : SimpleGenerates G f (perturbed base δ) ρ)
    (ha : Antisymmetric G δ) (hb : 0 < base) : Generates G f (perturbed base δ) ρ := by
  intro F hv hf
  have hg := h F hv hf
  have hF : Antisymmetric (G.without F) δ :=
    fun hadj => ha ((Graph.without_adj F).mp hadj).1
  exact ⟨fun hr => (hg.hit hr).toOpt (hg.positiveCycles hF hb),hg.miss⟩

/-- Theorem 19 under the simple-path reading of unique shortest path.
A positive base is the unit hop cost, or an arbitrary positive rescaling. -/
theorem theorem19_simple (ha : Antisymmetric G δ) (hb : 0 < base)
    (h : SimpleGenerates G f (perturbed base δ) ρ) :
    RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧ Restorable G f ρ := by
  have hg := h.toGenerates ha hb
  exact theorem19 ⟨ha,fun F hv hf _ _ hr => ⟨_,(hg F hv hf).hit hr⟩⟩ hg

end RestorableShortestPaths
