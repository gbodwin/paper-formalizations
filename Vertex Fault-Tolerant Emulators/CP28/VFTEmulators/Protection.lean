import VFTEmulators.Cases
import VFTEmulators.Expansion
import Mathlib.Data.Finset.Max

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] {G : Graph V} {u v : V} {n m t : ℕ}

theorem thin {a : ℝ≥0∞} (p : Route G unitW ∅ u v a) :
    ∃ D ⊆ G, Route D unitW ∅ u v a ∧ (D.card : ℝ≥0∞) ≤ a := by
  induction p with
  | nil h => exact ⟨∅,empty_subset _,.nil h,by simp⟩
  | @cons x y z c hx e _ ih =>
    obtain ⟨D,sub,q,h⟩ := ih
    have le : ((insert s(x,y) D).card : ℝ≥0∞) ≤ (D.card : ℝ≥0∞) + 1 := by
      exact_mod_cast card_insert_le _ _
    refine ⟨insert s(x,y) D,insert_subset e.2 sub,
      .cons hx ⟨e.1,mem_insert_self ..⟩ (q.mono (subset_insert ..)),?_⟩
    rw [unitW,add_comm]
    exact le.trans (add_le_add h le_rfl)

/-- Simultaneous choice, independent of future fault sets. Every sufficiently close
pair receives a single shortest base walk, stored as its supporting edges. -/
theorem short_record (G : Graph V) (u v : V) (t : ℕ) :
    ∃ D ⊆ G, D.card ≤ t ∧ ∀ n : ℕ, n ≤ t → Route G unitW ∅ u v n →
      dist D unitW ∅ u v ≤ n := by
  by_cases h : dist G unitW ∅ u v ≤ t
  · obtain ⟨m,eq,p⟩ := attained (fun _ _ _ => unit_nat)
      (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _)))
    obtain ⟨D,sub,q,hc⟩ := thin p
    refine ⟨D,sub,?_,fun n _ r => (dist_le q).trans (eq.ge.trans (dist_le r))⟩
    exact_mod_cast hc.trans (eq.ge.trans h)
  · exact ⟨∅,empty_subset _,Nat.zero_le _,fun n hn p =>
      (h ((dist_le p).trans (by exact_mod_cast hn))).elim⟩

/-- Base edge girth condition in deletion-distance form. -/
def girthAbove (G : Graph V) (t : ℕ) : Prop :=
  ∀ x y, s(x,y) ∈ G → x ≠ y ∧ (t : ℝ≥0∞) < dist (G.erase s(x,y)) unitW ∅ x y

abbrev Copies (V : Type*) (m : ℕ) := V × Fin m

def record (G : Graph V) (t : ℕ) (h : Sym2 (Copies V m)) : Graph V :=
  (short_record G (orientation h).1.1 (orientation h).2.1 t).choose

theorem record_size (G : Graph V) (t : ℕ) (h : Sym2 (Copies V m)) :
    record G t h ⊆ G ∧ (record G t h).card ≤ t :=
  ⟨(short_record G (orientation h).1.1 (orientation h).2.1 t).choose_spec.1,
   (short_record G (orientation h).1.1 (orientation h).2.1 t).choose_spec.2.1⟩

theorem record_path {x y : Copies V m} (hn : n ≤ t) (p : Route G unitW ∅ x.1 y.1 n) :
    dist (record G t s(x,y)) unitW ∅ x.1 y.1 ≤ n := by
  have spec := (short_record G (orientation s(x,y)).1.1
    (orientation s(x,y)).2.1 t).choose_spec.2.2 n hn
  change Route G unitW ∅ (orientation s(x,y)).1.1 (orientation s(x,y)).2.1 n →
    dist (record G t s(x,y)) unitW ∅ (orientation s(x,y)).1.1 (orientation s(x,y)).2.1 ≤ n at spec
  have hh := orient_eq s(x,y)
  rcases Sym2.eq_iff.mp hh with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [hx,hy] at spec
    exact spec p
  · rw [hx,hy] at spec
    rw [reverse_cost (fun _ _ => rfl)]
    exact spec p.back

theorem records_cross {x y : Copies V m} (hg : girthAbove G t) (e : Adj G x.1 y.1)
    (ht : 0 < t) : s(x.1,y.1) ∈ record G t s(x,y) := by
  by_contra h
  have sub := (record_size G t s(x,y)).1
  have sub' : record G t s(x,y) ⊆ G.erase s(x.1,y.1) :=
    fun a ha => mem_erase.mpr ⟨fun he => h (he ▸ ha),sub ha⟩
  have p : Route G unitW ∅ x.1 y.1 (↑(1 : ℕ)) := by
    simpa [unitW] using Route.cons (w := unitW) (notMem_empty _) e (.nil (notMem_empty _))
  exact (not_le_of_gt (hg _ _ e.2).2) ((antitone sub' _ _ _ _).trans
    ((record_path (x := x) (y := y) ht p).trans (by exact_mod_cast ht)))

variable [Fintype V]
def blowup (G : Graph V) (m : ℕ) : Graph (Copies V m) :=
  links fun x y => Adj G x.1 y.1

theorem blowup_adj {x y : Copies V m} : Adj (blowup G m) x y ↔ Adj G x.1 y.1 := by
  classical
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp h
    have h' : Adj G u.1 v.1 := (mem_filter.mp hu).2.2
    change s(u,v) = s(x,y) at e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h'
    · exact h'.rev
  · intro h
    have ne : x ≠ y := fun he => h.1 (congrArg Prod.fst he)
    exact ⟨ne,mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,ne,h⟩,rfl⟩⟩

variable {x y : Copies V m} {S F : Finset (Copies V m)} {H : Graph (Copies V m)}

theorem project_hops (p : Trace (hop (blowup G m)) x y n S) :
    Route G unitW ∅ x.1 y.1 n := by
  induction p with
  | nil => rw [Nat.cast_zero]; exact .nil (notMem_empty _)
  | @cons x y z a b S T e _ ih =>
    rw [Nat.cast_add,e.2.1,Nat.cast_one]
    exact .cons (notMem_empty _) (blowup_adj.mp e.1) ih

def guards (G : Graph V) (t : ℕ) (H : Graph (Copies V m)) (e : Sym2 V) :=
  H.filter fun h => e ∈ record G t h

/-- If no protecting link survives, a short expansion projects into the
base graph with the demanded edge deleted, even if a walk backtracks. -/
theorem project_without {e : Sym2 V}
    (p : Trace (leg (blowup G m) H) x y n S) (hn : n ≤ t) (hd : Disjoint S F)
    (absent : ∀ a b, a ≠ b → a ∉ F → b ∉ F → s(a,b) ∉ guards G t H e) :
    dist (G.erase e) unitW ∅ x.1 y.1 ≤ n := by
  induction p with
  | nil => simp [self _ _ (notMem_empty _)]
  | @cons x y z a b S T q _ ih =>
    obtain ⟨hs,ht⟩ := disjoint_union_left.mp hd
    obtain ⟨hx,hy,_⟩ := hop_info q.2
    have h := absent x y q.1.1 (disjoint_left.mp hs hx) (disjoint_left.mp hs hy)
    have sub : record G t s(x,y) ⊆ G.erase e := by
      intro j hj
      exact mem_erase.mpr ⟨fun eq => h (mem_filter.mpr ⟨q.1.2,eq ▸ hj⟩),
        (record_size ..).1 hj⟩
    rw [Nat.cast_add]
    apply (tri _ _ _ x.1 y.1 z.1).trans
    exact add_le_add ((antitone sub _ _ _ _).trans
      (record_path (x := x) (y := y) (by omega) (project_hops q.2))) (ih (by omega) ht)

end
end VFTEmulators
