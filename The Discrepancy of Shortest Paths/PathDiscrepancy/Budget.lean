import PathDiscrepancy.Cross

/-! §§5.7, 5.10 and 5.11. A first-prefix extraction is made on residual
vertices. Charge the crossing pairs at the instant their first endpoint
leaves availability. This uses Case 2 on the earliest surviving block.
It also counts the final remainder, before restricting the edge set. -/
namespace PathDiscrepancy
open Finset
variable {V : Type*} [DecidableEq V]

def leftover (q : List V) (Y : Finset V) (C : Finset (List V)) :=
  (pairs q).toFinset.filter (fun e => e.1 ∈ Y ∧ e.2 ∈ Y ∧
    ∀ b ∈ C, ¬ (e.1 ∈ b ∧ e.2 ∈ b))

variable {Y : Finset V} {C P : Finset (List V)} {k : ℕ}

theorem retained_pair {e : V × V} {q : List V} (he : e ∈ pairs q)
    (hu : e.1 ∈ Y) (hv : e.2 ∈ Y) : e ∈ pairs (retain Y q) := by
  apply (pair_mem _ _).mpr
  simpa [retain,hu,hv] using retain_infix Y ((pair_mem _ _).mp he)

omit [DecidableEq V] in
theorem pairs_length (p : List V) : (pairs p).length ≤ p.length := by
  induction p using List.twoStepInduction with
  | nil => simp [pairs]
  | singleton => simp [pairs]
  | cons_cons x y t _ ih =>
    rw [pairs,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (ih y)

theorem final_remainder (q : List V) (Y : Finset V) :
    (leftover q Y ∅).card ≤ (retain Y q).length := by
  apply le_trans _ (pairs_length (retain Y q))
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card
  intro e he
  obtain ⟨hp,hu,hv,_⟩ := mem_filter.mp he
  exact List.mem_toFinset.mpr (retained_pair (List.mem_toFinset.mp hp) hu hv)

theorem charge_two (q b : List V) (nd : q.Nodup)
    (seg : retain b.toFinset (retain Y q) <:+: retain Y q) (C : Finset (List V)) :
    (leftover q Y (insert b C)).card ≤ (leftover q (Y \ b.toFinset) C).card + 2 := by
  let r := retain Y q
  let F := (pairs r).filter (crosses b.toFinset)
  have hF : F.toFinset.card ≤ 2 :=
    (List.toFinset_card_le F).trans (two_ends _ _ (nd.filter _) seg)
  apply le_trans _ (Nat.add_le_add (le_refl _) hF)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro e he
  obtain ⟨hp,hu,hv,no⟩ := mem_filter.mp he
  have notboth := no b (mem_insert_self _ _)
  have hm := retained_pair (List.mem_toFinset.mp hp) hu hv
  by_cases hit : e.1 ∈ b ∨ e.2 ∈ b
  · apply mem_union.mpr
    right
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨hm,by simp only [crosses,decide_eq_true_eq,List.mem_toFinset]; tauto⟩
  · apply mem_union.mpr
    left
    refine mem_filter.mpr ⟨hp,mem_sdiff.mpr ⟨hu,?_⟩,mem_sdiff.mpr ⟨hv,?_⟩,
      fun a ha => no a (mem_insert_of_mem ha)⟩
    · exact fun m => hit (.inl (List.mem_toFinset.mp m))
    · exact fun m => hit (.inr (List.mem_toFinset.mp m))

theorem prefix_cover (hc : Undirected P) (Y : Finset V) (k : ℕ) (pos : 0 < k) :
    ∃ C, Cover P Y k C ∧ ∀ q ∈ P, (leftover q Y C).card ≤ k + 2*C.card := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases done : ∀ p ∈ P, (retain Y p).length < k
    · refine ⟨∅,?_,?_⟩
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
    push Not at done
    obtain ⟨p,hp,sz⟩ := done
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
    have strict : Y \ Z ⊂ Y :=
      ⟨sdiff_subset,fun bad => (mem_sdiff.mp (bad (zy hx))).2 hx⟩
    obtain ⟨C,hC,cap⟩ := ih _ strict
    have fresh : ∀ a ∈ C, Disjoint b.toFinset a.toFinset := by
      intro a ha
      rw [disjoint_left]
      intro u hu hua
      exact (mem_sdiff.mp (hC.inside (mem_biUnion.mpr ⟨a,ha,hua⟩))).2 hu
    have nb : b ∉ C := fun hb => disjoint_left.mp (fresh b hb) hx hx
    refine ⟨insert b C,⟨?_,?_,?_⟩,?_⟩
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
      simp only [occupied,Z,mem_sdiff,mem_inter,mem_union] at *
      grind
    · intro q hq
      have h := charge_two q b (hc.1.simple _ hq) (residual_segment hc hp hq take) C
      rw [card_insert_of_notMem nb]
      apply h.trans
      exact (Nat.add_le_add (cap q hq) (le_refl 2)).trans (by omega)

end PathDiscrepancy
