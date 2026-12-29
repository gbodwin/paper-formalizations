import Better.Forest
import Better.RealBounds

namespace Better.Delete
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Edges (V : Type*) := Finset (Sym2 V)

omit [Fintype V] in
def graph (A : Edges V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u,v) ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem graph_mono {A B : Edges V} (h : A ⊆ B) : graph A ≤ graph B :=
  fun _ _ e => ⟨e.1,h e.2⟩

/-- Vertices reached in at most k rounds. The binding outside the
filter shares the previous round across all vertices. -/
def front (A : Edges V) (x : V) (k : ℕ) : Finset V :=
  (List.range k).foldl (fun R _ =>
    univ.filter fun y => y ∈ R ∨ ∃ z ∈ R, z ≠ y ∧ s(z,y) ∈ A) {x}

theorem front_step (A : Edges V) (x : V) (k : ℕ) :
    front A x (k+1) = univ.filter fun y => y ∈ front A x k ∨
      ∃ z ∈ front A x k, z ≠ y ∧ s(z,y) ∈ A := by
  ext y
  simp [front,List.range_succ]

theorem front_iff (A : Edges V) (x y : V) (k : ℕ) :
    y ∈ front A x k ↔ (graph A).edist x y ≤ k := by
  induction k generalizing y with
  | zero => simp [front,SimpleGraph.edist_eq_zero_iff]; exact eq_comm
  | succ k ih =>
    simp only [front_step,mem_filter,mem_univ,true_and,ih]
    constructor
    · rintro (h|⟨z,hz,ne,m⟩)
      · exact h.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ k))
      have e := SimpleGraph.edist_eq_one_iff_adj.mpr (show (graph A).Adj z y from ⟨ne,m⟩)
      have t := (graph A).edist_triangle (u := x) (v := z) (w := y)
      rw [e] at t
      exact t.trans (by simpa using add_le_add hz (le_refl (1 : ℕ∞)))
    intro h
    obtain ⟨m,eq,hm⟩ := ENat.le_natCast_iff.mp h
    by_cases low : m ≤ k
    · exact Or.inl (eq.le.trans (ENat.natCast_le_natCast.mpr low))
    obtain rfl : m = k+1 := by omega
    obtain ⟨p,l⟩ := SimpleGraph.exists_walk_of_edist_eq_coe eq
    have adj := p.adj_getVert_succ (show k < p.length by omega)
    rw [← l,p.getVert_length] at adj
    refine Or.inr ⟨p.getVert k,?_,adj⟩
    exact (p.take k).edist_le.trans (ENat.natCast_le_natCast.mpr (by simp [p.take_length]))

def passes (A B : Edges V) (P : Finset (V × V)) : Bool :=
  decide (((P ×ˢ range (Fintype.card V+1)).filter fun z =>
    z.1.2 ∈ front A z.1.1 z.2 ∧ z.1.2 ∉ front B z.1.1 z.2).card = 0)

def exactOn (A B : Edges V) (P : Finset (V × V)) : Prop :=
  ∀ p ∈ P, (graph B).edist p.1 p.2 = (graph A).edist p.1 p.2

theorem passes_iff {A B : Edges V} (sub : B ⊆ A) (P : Finset (V × V)) :
    passes A B P = true ↔ exactOn A B P := by
  simp only [passes,decide_eq_true_eq,card_eq_zero,filter_eq_empty_iff,mem_product,
    mem_range,front_iff,not_and,not_not]
  constructor
  · intro ok p hp
    apply le_antisymm _ (SimpleGraph.edist_anti (graph_mono sub))
    by_cases h : (graph A).Reachable p.1 p.2
    · obtain ⟨k,eq,le⟩ := ENat.le_natCast_iff.mp (Balls.component_bound h)
      rw [eq]
      exact @ok (p,k) ⟨hp,Nat.lt_succ_of_le le⟩ eq.le
    rw [SimpleGraph.edist_eq_top_of_not_reachable h]
    exact le_top
  rintro ok ⟨p,i⟩ ⟨hp,_⟩ hi
  exact (ok p hp).le.trans hi

/-- One test for each edge in the given order. -/
def sweep (A : Edges V) (P : Finset (V × V)) (B : Edges V) (es : List (Sym2 V)) : Edges V :=
  es.foldl (fun D e => if passes A (D.erase e) P then D.erase e else D) B

theorem sweep_step (A : Edges V) (P : Finset (V × V)) (B : Edges V) (e : Sym2 V)
    (es : List (Sym2 V)) :
    sweep A P B (e::es) = sweep A P (if passes A (B.erase e) P then B.erase e else B) es := rfl

def output (es : List (Sym2 V)) (P : Finset (V × V)) := sweep es.toFinset P es.toFinset es

theorem sweep_spec {A B : Edges V} {P : Finset (V × V)} (le : B ⊆ A)
    (ok : exactOn A B P) (es : List (Sym2 V)) :
    let D := sweep A P B es
    D ⊆ B ∧ exactOn A D P ∧
    ∀ J : SimpleGraph V, J ≤ graph D → (∀ p ∈ P, J.edist p.1 p.2 = (graph A).edist p.1 p.2) →
      ∀ u v, s(u,v) ∈ es → (graph D).Adj u v → J.Adj u v := by
  induction es generalizing B with
  | nil => exact ⟨Subset.refl _,ok,by simp⟩
  | cons e es ih =>
    let C := B.erase e
    let D := if passes A C P then C else B
    have cb : C ⊆ B := erase_subset _ _
    have ca := cb.trans le
    have db : D ⊆ B := by unfold D; split <;> simp [cb]
    have good : exactOn A D P := by
      unfold D
      split
      next h => exact (passes_iff ca P).mp h
      exact ok
    obtain ⟨ld,pres,kept⟩ := ih (db.trans le) good
    let L := sweep A P D es
    change L ⊆ B ∧ exactOn A L P ∧ _
    refine ⟨ld.trans db,pres,?_⟩
    intro J sub jp u v he adj
    rcases List.mem_cons.mp he with rfl | m
    · by_contra bad
      have jc : J ≤ graph C := by
        intro x y h
        have h' := (graph_mono (ld.trans db)) (sub h)
        refine ⟨h'.1,mem_erase.mpr ⟨?_,h'.2⟩⟩
        intro eq
        exact bad (J.mem_edgeSet.mp (eq ▸ J.mem_edgeSet.mpr h))
      have pass : passes A C P = true := by
        apply (passes_iff ca P).mpr
        intro p hp
        exact le_antisymm ((SimpleGraph.edist_anti jc).trans (jp p hp).le)
          (SimpleGraph.edist_anti (graph_mono ca))
      have mem : s(u,v) ∈ D := ld adj.2
      rw [show D = C from ite_eq_left pass] at mem
      exact notMem_erase _ _ mem
    exact kept J sub jp u v m adj

theorem result (es : List (Sym2 V)) (P : Finset (V × V)) :
    let G := graph es.toFinset
    let H := graph (output es P)
    H ≤ G ∧ (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
    (∀ J ≤ H, (∀ p ∈ P, J.edist p.1 p.2 = H.edist p.1 p.2) → J = H) ∧
    (H.edgeSet.ncard : ℝ) ≤ 36*((Fintype.card V:ℝ)^(2/3:ℝ)*(P.card:ℝ)^(2/3:ℝ) +
      (Fintype.card V:ℝ)*(P.card:ℝ)^(1/3:ℝ)) := by
  let H := graph (output es P)
  obtain ⟨sub,pres,kept⟩ := sweep_spec (P := P) (Subset.refl es.toFinset) (fun _ _ => rfl) es
  have unique : ∀ J ≤ H, (∀ p ∈ P, J.edist p.1 p.2 = H.edist p.1 p.2) → J = H := by
    intro J le dist
    apply le_antisymm le
    intro x y h
    exact kept J le (fun p hp => (dist p hp).trans (pres p hp)) x y
      (List.mem_toFinset.mp (sub h.2)) h
  refine ⟨graph_mono sub,pres,unique,?_⟩
  obtain ⟨J,le,dist,size⟩ := Better.upper_real H P
  rwa [unique J le dist] at size
end Better.Delete
