import VFTEmulators.CutAllLengths
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d k j : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Tape V d k)

def cut_shortcuts := univ.biUnion fun i : Fin k => (cut_successes X f b hd t i).image link

theorem cut_paid {e : Sym2 V} (he : e ∈ X.G)
    {F : Finset V} (h : cutGate X (cut_state X f b hd t (X.past e)).2 f k e F) :
    e ∈ cut_span X f b hd t ∧
    paths b k d (full hd t) ((cut_state X f b hd t (X.past e)).1 ++ [e])
      (orientation e).1 (orientation e).2 F ⊆ cut_shortcuts X f b hd t := by
  have same (i : Fin k) : cut_before X f k b (full hd t) (t i) e = cut_state X f b hd t (X.past e) := by
    unfold cut_before cut_move
    rw [restore hd]
    rfl
  constructor
  · obtain ⟨r,eq,rest⟩ := X.splitAt he
    unfold cut_span
    rw [eq]
    let step' := cut_step X f k (paths b k d (full hd t))
    let a := step' (cut_state X f b hd t (X.past e)) e
    have after : cut_state X f b hd t (X.past e ++ e :: r) = r.foldl step' a := by
      simp [cut_state,step',a,List.foldl_append]
    rw [after]
    have yes : e ∈ a.1 := by
      unfold a step' cut_step
      dsimp only
      split
      · simp
      rename_i no
      exact (no ⟨F,h⟩).elim
    have inc : a.1 <+: (r.foldl step' a).1 := by
      clear yes after eq rest
      generalize a = z
      induction r generalizing z with
      | nil => exact List.prefix_refl _
      | cons u r ih =>
        apply List.IsPrefix.trans _ (ih (step' z u))
        unfold step' cut_step
        dsimp only
        split <;> simp
    exact List.mem_toFinset.mpr (inc.subset yes)
  intro u hu
  obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_image.mp hu
  simp only [mem_filter,mem_univ,true_and,orient_eq] at mem
  obtain ⟨ne,p,done,hit⟩ := mem
  have size : 2 ≤ p.length := by
    have m := done.2.2.2.1
    cases p with
    | nil => simp [chainEdges] at m
    | cons x p =>
      cases p with
      | nil => simp [chainEdges] at m
      | cons => simp
  have upper := done.2.2.1
  let i : Fin k := ⟨p.length-2,by omega⟩
  let v : List.Vector V (i.val+2) := ⟨p,by dsimp [i]; omega⟩
  apply mem_biUnion.mpr
  refine ⟨i,mem_univ _,mem_image.mpr ⟨(e,v),?_,?_⟩⟩
  · simp only [cut_successes,Bet.hits,cut_trials,cut_offer,cut_demand,mem_filter,mem_univ,true_and,and_true,same]
    refine ⟨⟨he,⟨F,h⟩,x,y,ne,done⟩,?_⟩
    rw [← readCoin hd t i e v]
    exact hit
  simp [link,v,done.1,done.2.1]

theorem cut_contains (l r : List (Sym2 V)) (eq : X.order = l ++ r) :
    (cut_state X f b hd t l).2 ⊆ cut_span X f b hd t ∪ cut_shortcuts X f b hd t →
    cut_algorithm X f k b d (full hd t) ⊆ cut_span X f b hd t ∪ cut_shortcuts X f b hd t := by
  induction r generalizing l with
  | nil =>
    simp only [List.append_nil] at eq
    subst l
    exact id
  | cons e r ih =>
    intro prev
    apply ih (l ++ [e]) (by simpa using eq)
    have nd : X.order.Nodup := (ordered X.G X.W).2.1
    rw [eq] at nd
    have ne : e ∉ l := fun m => (List.nodup_append.mp nd).2.2 e m _ (by simp) rfl
    have old : X.past e = l := by simp [Input.past,Input.rank,eq,List.idxOf_append_of_notMem ne]
    have he : e ∈ X.G := ((ordered X.G X.W).2.2 e).mp (show e ∈ X.order by rw [eq];simp)
    have st : cut_state X f b hd t (l ++ [e]) = cut_step X f k
        (paths b k d (full hd t)) (cut_state X f b hd t l) e := by simp [cut_state,List.foldl_append]
    rw [st]
    unfold cut_step
    dsimp only
    split
    · rename_i yes
      have a := cut_paid X f b hd t he (F := yes.choose)
      rw [old] at a
      obtain ⟨m,cut_sub⟩ := a yes.choose_spec
      exact union_subset (insert_subset (mem_union_left _ m) prev) (cut_sub.trans subset_union_right)
    exact prev

theorem cut_lemma_3_2 (hk : 0 < k) {B : ℕ} (pos : 0 < b) (size : b ≤ B*d) (r : ℕ) :
    ∃ E : Finset (Tape V d k), 2^r*E.card ≤ k*Fintype.card (Tape V d k) ∧
      (∀ t : Tape V d k, Emulator X.G (cut_algorithm X f k b d (full hd t))
        (undirected X.W) (f/(2*k)) (2*k-1)) ∧
      ∀ t ∉ E, cut_algorithm X f k b d (full hd t) ⊆ cut_span X f b hd t ∪ cut_shortcuts X f b hd t ∧
        (cut_shortcuts X f b hd t).card ≤ ∑ i : Fin k, 2*(2*(cut_span X f b hd t).card*B^i.val+r) := by
  let E := fun i : Fin k => cut_tooMany X f b hd i B r
  refine ⟨univ.biUnion E,?_,fun t => cut_stretch _ _ _ _ _ hk _,fun a ha =>
    ⟨cut_contains X f b hd a [] X.order rfl (empty_subset _),?_⟩⟩
  · refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin k))) =>
      cut_excess X f b hd i pos size r)
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro i hi
  apply card_image_le.trans
  exact le_of_not_gt (fun gt => ha (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,gt⟩⟩))
end
end VFTEmulators.Length
