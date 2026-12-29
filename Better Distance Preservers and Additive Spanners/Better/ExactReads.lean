import Better.Program
namespace Better.Matrix
open Delete Finset
variable {n : ℕ} {A B : Edges (Fin n)} {M N : Array Bool}

noncomputable def component (G : SimpleGraph (Fin n)) (x : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (G.Reachable x)

theorem trace_set (h : Models M A) (x y : Fin n) :
    ((scan M x y n).trace.map Prod.fst).toFinset =
      component (graph A) x ×ˢ (univ : Finset (Fin n)) := by
  classical
  ext ⟨u,v⟩
  simp only [component,List.mem_toFinset,queried h,mem_product,mem_filter,mem_univ,true_and,and_true]

theorem exact_reads (h : Models M A) (x y : Fin n) :
    (scan M x y n).trace.length = (component (graph A) x).card*n := by
  have eq := congrArg Finset.card (trace_set h x y)
  rwa [List.toFinset_card_of_nodup (scan_sound h x y n).distinct,List.length_map,
      card_product,card_univ,Fintype.card_fin] at eq

theorem trial_cost (h : Models M A) (g : Models N B) (ps : List (Arc n)) :
    (trial M N ps).2 =
    (ps.map fun p => ((component (graph A) p.1).card + (component (graph B) p.1).card)*n).sum := by
  simp only [trial,List.map_map,Function.comp_def,comparePair,exact_reads h,exact_reads g,add_mul]

theorem trace_valid (h : Models M A) (x y : Fin n) :
    let log := (scan M x y n).trace
    (log.map Prod.fst).Nodup ∧
    (∀ u v, (u,v) ∈ log.map Prod.fst ↔ (graph A).Reachable x u) ∧
    (∀ q ∈ log, index q.1.1 q.1.2 < M.size ∧
      (q.2 = true ↔ (graph A).Adj q.1.1 q.1.2)) :=
  ⟨(scan_sound h x y n).distinct,queried h x y,
    fun q hq => ⟨h.in_bounds q.1.1 q.1.2,(scan_sound h x y n).correct _ hq⟩⟩
end Better.Matrix
