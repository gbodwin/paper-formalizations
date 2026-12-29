import Spanning.StageCert

namespace Spanning.Stage
open Finset Multi Color Scan GeneralRead
variable {n r : ℕ} {I : Input n} {m : Mode} {hn : 2 ≤ n} {s : Seeds I m r}
  {T : Indices I m → Table I.graph m} {a : Indices I m → Layer n} {x : Indices I m → ℕ}

noncomputable def graph (I : Input n) (hn : 2 ≤ n) (m : Mode)
    (T : Indices I m → Table I.graph m) :=
  Table.unionGraph T (deg I.graph) (levelAt I m) (cutoff I hn m)

theorem size_all (v : ∀ i, Verifies I hn m r s i (T i) (a i) (x i)) :
    property I.graph hn m r (graph I hn m T) := by
  let ell := levelAt I m
  let δ := cutoff I hn m
  let sets := fun i => (T i).output (ell i)
  have incl : graph I hn m T ⊆ smallEdges I.graph δ ∪ univ.biUnion sets := by
    intro e he
    obtain ⟨g,low|⟨i,h⟩⟩ := mem_filter.mp he
    · exact mem_union_left _ (mem_filter.mpr ⟨g,low⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨g,h⟩⟩)
  refine ⟨Table.stretch T _ _ _ (occupied_cover (base_spec m hn).1
      (cutoff_threshold _ _ _)) (fun i => (v i).2.2.2.1),?_⟩
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card incl).trans (card_union_le ..)))
  rw [Nat.mul_add,totalBudget]
  apply Nat.add_le_add (low_cost I.simple (cutoff_exact _ hn m) r)
  apply le_trans _ (Nat.mul_le_mul_right _ (axis_count I.graph (base m n)))
  rw [← card_univ]
  apply finite_union
  exact fun i _ => (v i).2.2.2.2.1

noncomputable def compiled (I : Input n) (hn : 2 ≤ n) (m : Mode)
    (a : Indices I m → Layer n) : GeneralRead.Code n :=
  ⟨I.degree,cutoff I hn m,univ.toList.map a⟩

theorem query_all (v : ∀ i, Verifies I hn m r s i (T i) (a i) (x i)) :
    Checks m I (some (compiled I hn m a)) (graph I hn m T) := by
  apply verified
  · intro c h
    cases h
    refine ⟨by simpa [compiled] using axis_count I.graph (base m n),?_⟩
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact (v i).2.1
  intro u w
  change (I.adj u w && (query m (compiled I hn m a) u w).val) = true ↔ _
  have g (i) := (v i).2.2.1 u w
  simp only [Bool.and_eq_true,Input.adj,decide_eq_true_eq,query,Memory.CPU.seq_val,
    Memory.CPU.load,Memory.CPU.lt,compiled,Bool.or_eq_true,some_layer,← degree_match,
    graph,Table.unionGraph,mem_filter]
  have e : (∃ q ∈ univ.toList.map a,
        (atLayer m q u w (min (deg I.graph u) (deg I.graph w))).val = true) ↔
      ∃ i, (T i).accepts (deg I.graph) (levelAt I m i) (key u w) = true := by
    constructor
    · rintro ⟨q,hq,hb⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      exact ⟨i,(g i).symm.trans hb⟩
    · rintro ⟨i,hb⟩
      exact ⟨a i,List.mem_map.mpr ⟨i,mem_toList.mpr (mem_univ _),rfl⟩,(g i).trans hb⟩
  rw [e,degree_order]
  exact and_congr Iff.rfl (or_congr ⟨of_decide_eq_true,decide_eq_true⟩ Iff.rfl)

end Spanning.Stage
