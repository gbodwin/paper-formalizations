import Report
set_option maxHeartbeats 600000
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

open CanonicalSegments
theorem original_rows (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) :
    let k := Nat.nthRoot 3 (8*c.n^2)
    let z := stream c (Dense.lists c)
    ∃ T : ChainDistance.Context (Fin c.n) (Fin k),
      Packed c T ∧ Pre.Layout c T (ShortcutRAM.start c) ∅ ∧
      ChainCover.IsCover T (c.n/k) ∧
      (∀ u v : Fin c.n, selectedAt c z.ram u v ↔ selectedAt c (ShortcutRAM.start c) u v) ∧
      z.out.Nodup ∧ z.out.toFinset = T.base.image pack ∧
      z.cost ≤ 9000000099*(1+k+T.base.card) := by
  obtain ⟨_,_,bank,_,T,P,L,_,cov⟩ := raw_cover ok hn ac
  have st := Dense.start_lists c
  have hl := P.count ▸ (width_bound ok hn).2
  have len (d : ℕ) : rowLength (Dense.lists c) c d = Pre.size c d := by
    rw [rowLength,st.2 11 (by decide)];rfl
  have cells (d i : ℕ) : item (Dense.lists c) c d i = Pre.item c d i := by
    rw [item,st.2 12 (by decide)];rfl
  have p : Encodes (Dense.lists c) T.chains := ⟨st.1.trans P.count,
    fun d => (len d.val).trans (P.lens d),
    fun d j => (cells d.val j.val).trans (P.items d j)⟩
  have edge (u v : Fin c.n) : (u,v) ∈ output T.chains ↔ selectedAt c (ShortcutRAM.start c) u v := by
    rw [← encode_iff p]
    have eq : slots (Dense.lists c) c = Pre.slots c := st.1
    simp only [oneRow,eq,len,cells]
    exact (bank u v).symm
  have same : output T.chains = T.base := by
    ext ⟨u,v⟩
    rw [edge];simpa [selectedAt] using L.chosen u v
  obtain ⟨eq,nd,words,_,bound,_⟩ := result_stream p hl (empty_selection c) T.disjoint
  rw [same] at words bound
  refine ⟨T,P,L,cov,?_,nd,words,bound⟩
  intro u v
  rw [eq,(super_shortcuts p hl (empty_selection c) T.disjoint).1,edge]

end ShortcutRAM.Fast
