import PathDiscrepancy.PrefixRun

/-! Every run, including the executable scan, satisfies the charging estimate. -/
namespace PathDiscrepancy
open Finset
universe u
variable {V : Type u} [DecidableEq V]
variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

theorem Extraction.valid (hc : Undirected P) (pos : 0 < k) (run : Extraction P k Y C) :
    Cover P Y k C ∧ ∀ q ∈ P, (leftover q Y C).card ≤ k + 2*C.card := by
  induction run with
  | @stop Y done =>
    refine ⟨?_,?_⟩
    · constructor
      · simp
      · simp
      · intro q hq
        have nd : (retain Y q).Nodup := (hc.1.simple q hq).filter _
        rw [show occupied (∅ : Finset (List V)) = ∅ by simp [occupied],sdiff_empty,
          ← retain_toFinset,List.toFinset_card_of_nodup nd]
        exact done q hq
    · intro q hq
      exact (final_remainder q Y).trans ((done q hq).le.trans (Nat.le_add_right _ _))
  | @step Y C p hp sz rest ih =>
    let b := (retain Y p).take k
    let Z := b.toFinset
    have take : b <:+: retain Y p := (List.take_prefix _ _).isInfix
    have sub : b.Sublist p := take.sublist.trans List.filter_sublist
    have zy : Z ⊆ Y := fun _ hx =>
      of_decide_eq_true (List.mem_filter.mp (take.subset (List.mem_toFinset.mp hx))).2
    have zp : Z ⊆ p.toFinset := fun _ hx =>
      List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hx))
    have hz : Z.card = k := by
      unfold Z
      rw [List.toFinset_card_of_nodup ((hc.1.simple p hp).sublist sub)]
      exact (List.length_take.trans (min_eq_left sz))
    obtain ⟨x,hx⟩ := card_pos.mp (hz.symm ▸ pos)
    obtain ⟨hC,cap⟩ := ih
    have fresh : ∀ a ∈ C, Disjoint b.toFinset a.toFinset := by
      intro a ha
      rw [disjoint_left]
      intro u hu hua
      exact (mem_sdiff.mp (hC.inside (mem_biUnion.mpr ⟨a,ha,hua⟩))).2 hu
    have nb : b ∉ C := fun hb => disjoint_left.mp (fresh b hb) hx hx
    change Cover P Y k (insert b C) ∧ ∀ q ∈ P, (leftover q Y (insert b C)).card ≤ k + 2*(insert b C).card
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨p,hp,Z,zy,zp,hz,(retain_sublist (hc.1.simple p hp) sub).symm⟩
      obtain ⟨r,hr,W,hw,wr,wn,e⟩ := hC.blocks _ ha
      exact ⟨r,hr,W,hw.trans sdiff_subset,wr,wn,e⟩
    · intro a ha d hd ne
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hd with rfl|hd
      · exact (ne rfl).elim
      · exact fresh _ hd
      · exact (fresh _ ha).symm
      · exact hC.disjoint ha hd ne
    · intro r hr
      apply lt_of_le_of_lt _ (hC.remainder r hr)
      apply card_le_card
      rw [occupied,biUnion_insert]
      intro u hu
      obtain ⟨both,out⟩ := mem_sdiff.mp hu
      obtain ⟨hy,hr⟩ := mem_inter.mp both
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr
        ⟨hy,fun m => out (mem_union.mpr (.inl m))⟩,hr⟩,fun m => out (mem_union.mpr (.inr m))⟩
    · intro q hq
      have h := charge_two q b (hc.1.simple _ hq) (residual_segment hc hp hq take) C
      rw [card_insert_of_notMem nb]
      apply h.trans
      exact (Nat.add_le_add (cap q hq) (le_refl 2)).trans (by omega)

end PathDiscrepancy

