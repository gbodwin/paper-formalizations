import EpicFail.Approx

noncomputable section
namespace EpicFail
open Cover
variable {V : Type*} [DecidableEq V] {E H J F C : Edges V} {w : Weight V}
  {e : Sym2 V} {k f : ℕ} {L : List (Sym2 V)}

theorem Cycle.min_size (hc : Cycle C) : 3 ≤ C.card := by
  obtain ⟨G,x,p,hp,rfl⟩ := hc
  rw [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup, p.length_edges]
  exact (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2

/-- Definition 8 specialized to the missing-edge queries in Algorithm 2.
A simple path between the endpoints of e closes to a simple cycle with e. -/
def Demand (J : Edges V) (e : Sym2 V) (k : ℕ) (P : Edges V) (d : ℕ) : Prop :=
  P ⊆ J ∧ e ∉ P ∧ Cycle (insert e P) ∧
    ((d = 1 ∧ P.card ≤ 2*k-1) ∨ (d = 2 ∧ P.card ≤ k))

theorem bounded_demand (J : Edges V) (e : Sym2 V) (k : ℕ) :
    Bounded J (2*k-1) (Demand J e k) := by
  rintro P d ⟨h,hne,hc,hd⟩
  have ht := hc.min_size
  rw [Finset.card_insert_of_notMem hne] at ht
  exact ⟨h,by omega⟩

def cut (J : Edges V) (e : Sym2 V) (k : ℕ) : Edges V :=
  (approximation (bounded_demand J e k)).choose

theorem cut_spec (J : Edges V) (e : Sym2 V) (k : ℕ) :
    cut J e k ⊆ J ∧ Feasible (Demand J e k) (cut J e k) ∧
    ∀ O, Feasible (Demand J e k) O → (cut J e k).card ≤ (2*k-1) * O.card := by
  obtain ⟨hs,hc,_,_,_,ho⟩ := (approximation (bounded_demand J e k)).choose_spec
  exact ⟨hs,hc,fun O h => (ho O h).2⟩

def accept (k f : ℕ) (J : Edges V) (e : Sym2 V) : Prop :=
  (cut J e k).card ≤ (2*k-1)*f

theorem expensive_accept (he : e ∈ E) (hJ : J ⊆ E) (hne : e ∉ J)
    (hs : ∀ b ∈ J, w b ≤ w e) (bad : Need true E w f (2*k-1) J e) : accept k f J e := by
  obtain ⟨F,hF,hsafe,hbad⟩ := bad
  have hf : Feasible (Demand J e k) (J ∩ F) := by
    rintro P d ⟨hP,hnot,hc,hd⟩
    have hh : Hits (insert e P) (J ∩ F) k := by
      refine hits_of_expensive hc (Finset.insert_subset_iff.mpr ⟨he,hP.trans hJ⟩)
        (Finset.mem_insert_self _ _) (hsafe rfl) ?_ ?_ hbad
      · rw [Finset.erase_insert hnot]; exact hP
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl|h
        · exact le_rfl
        · exact hs b (hP h)
    have hsame : insert e P ∩ (J ∩ F) = P ∩ (J ∩ F) := by
      ext b
      simp only [Finset.mem_inter,Finset.mem_insert]
      grind
    unfold Hits at hh
    rw [hsame, Finset.card_insert_of_notMem hnot] at hh
    have hmin := hc.min_size
    rw [Finset.card_insert_of_notMem hnot] at hmin
    omega
  exact ((cut_spec J e k).2.2 _ hf).trans (Nat.mul_le_mul_left _
    ((Finset.card_le_card Finset.inter_subset_right).trans hF.2))

theorem sorted_skip {rule : Rule V} (hn : L.Nodup) (hs : Sorted L w) (he : e ∈ L)
    (hno : e ∉ run rule L) :
    ∃ J ⊆ run rule L, (∀ b ∈ J, w b ≤ w e) ∧ ¬ rule J e := by
  induction L with
  | nil => simp at he
  | cons a L ih =>
    obtain ⟨_,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨hw,ho⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp he with rfl|he
    · refine ⟨_,run_step _ _ _,fun b hb => hw b (List.mem_toFinset.mp (run_sub _ _ hb)),
        fun h => hno ?_⟩
      rw [run]; split
      · exact Finset.mem_insert_self _ _
      · contradiction
    · obtain ⟨J,hj,h⟩ := ih hl ho he (fun h => hno (run_step _ _ _ h))
      exact ⟨J,hj.trans (run_step _ _ _),h⟩

/-- Lemma 7.3, for the greedy cut trace chosen above. -/
theorem algorithm_two_correct (hL : L.toFinset = E) (hn : L.Nodup) (hs : Sorted L w)
    (hk : 0 < k) (f : ℕ) : EFT E (run (accept k f) L) w f (2*k-1) := by
  have ht : 0 < 2*k-1 := by omega
  have sub : run (accept k f) L ⊆ E := hL ▸ run_sub _ _
  intro F hF hf x y
  refine ⟨updated_ge _ _ _ _ _,stretch ht ?_⟩
  intro u v he
  by_cases h : s(u,v) ∈ run (accept k f) L
  · rw [updated_eq h]
    exact (direct he).trans (le_mul_of_one_le_left' (Nat.one_le_cast.mpr ht))
  · obtain ⟨he',hsafe⟩ := Finset.mem_sdiff.mp he
    obtain ⟨J,hj,hw,hno⟩ := sorted_skip hn hs (List.mem_toFinset.mp (hL.symm ▸ he')) h
    exact (more_edges hj).trans (le_of_not_gt fun hbad =>
      hno (expensive_accept he' (hj.trans sub) (fun h' => h (hj h')) hw
        ⟨F,⟨hF,hf⟩,fun _ => hsafe,hbad⟩))

/-- Lemma 7.4. -/
theorem algorithm_two_blocks (hn : L.Nodup) (k f : ℕ) :
    let H := run (accept k f) L
    ∃ B, Double H (rank L) k B ∧ B.card ≤ (2*k-1)*f * H.card := by
  let H := run (accept k f) L
  apply pack_blocks
  intro e he
  let J := prior H (rank L) e
  obtain ⟨hsub,hgood,_⟩ := cut_spec J e k
  refine ⟨cut J e k,hsub,inserted hn he,?_⟩
  intro C hC hc hl
  have sub : C.erase e ⊆ J := fun a ha =>
    Finset.mem_filter.mpr ⟨hC (Finset.mem_erase.mp ha).2,hl.2 a ha⟩
  have aux : ∀ d, (d = 1 ∧ (C.erase e).card ≤ 2*k-1) ∨ (d = 2 ∧ (C.erase e).card ≤ k) →
      d ≤ (C ∩ cut J e k).card := by
    intro d hd
    refine le_trans (hgood (C.erase e) d ⟨sub,Finset.notMem_erase _ _,?_,hd⟩)
      (Finset.card_le_card (Finset.inter_subset_inter (Finset.erase_subset _ _) (Finset.Subset.refl _)))
    rwa [Finset.insert_erase hl.1]
  rw [Finset.card_erase_of_mem hl.1] at aux
  exact ⟨fun h => aux 1 (by omega),fun h => aux 2 (by omega)⟩

end EpicFail
