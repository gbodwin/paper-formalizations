import VFTEmulators.VarAllLengths
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] [protocol : PathRule V] {d k j : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Tape V d k)

def var_shortcuts := univ.biUnion fun i : Fin k => (var_successes X f b hd t i).image link

theorem var_paid {e : Sym2 V} (he : e ∈ X.G)
    {F : Finset V} (h : forces X.G (var_state X f b hd t (X.past e)).2 (undirected X.W) f (2*k-1)
      (orientation e).1 (orientation e).2 F) :
    e ∈ var_span X f b hd t ∧
    selectedPaths b k d (full hd t) ((var_state X f b hd t (X.past e)).1 ++ [e])
      (orientation e).1 (orientation e).2 F ⊆ var_shortcuts X f b hd t := by
  have same (i : Fin k) : var_before X f k b (full hd t) (t i) e = var_state X f b hd t (X.past e) := by
    unfold var_before var_move
    rw [restore hd]
    rfl
  constructor
  · obtain ⟨r,eq,rest⟩ := X.splitAt he
    unfold var_span
    rw [eq]
    let step' := step X.G (undirected X.W) f (2*k-1) (selectedPaths b k d (full hd t))
    let a := step' (var_state X f b hd t (X.past e)) e
    have after : var_state X f b hd t (X.past e ++ e :: r) = r.foldl step' a := by
      simp [var_state,step',a,List.foldl_append]
    rw [after]
    have yes : e ∈ a.1 := by
      unfold a step' step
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
        unfold step' step
        dsimp only
        split <;> simp
    exact List.mem_toFinset.mpr (inc.subset yes)
  intro u hu
  obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_image.mp hu
  simp only [mem_filter,mem_univ,true_and,orient_eq] at mem
  obtain ⟨ne,p,done,sel,hit⟩ := mem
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
  · simp only [var_successes,Bet.hits,var_trials,var_offer,var_demand,mem_filter,mem_univ,true_and,and_true,same]
    refine ⟨⟨he,⟨F,h⟩,x,y,ne,done,sel⟩,?_⟩
    rw [← readCoin hd t i e v]
    exact hit
  simp [link,v,done.1,done.2.1]

theorem var_contains (l r : List (Sym2 V)) (eq : X.order = l ++ r) :
    (var_state X f b hd t l).2 ⊆ var_span X f b hd t ∪ var_shortcuts X f b hd t →
    selectedScan X.G X.W f k b d (full hd t) ⊆ var_span X f b hd t ∪ var_shortcuts X f b hd t := by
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
    have st : var_state X f b hd t (l ++ [e]) = step X.G (undirected X.W) f (2*k-1)
        (selectedPaths b k d (full hd t)) (var_state X f b hd t l) e := by simp [var_state,List.foldl_append]
    rw [st]
    unfold step
    dsimp only
    split
    · rename_i yes
      have a := var_paid X f b hd t he (F := yes.choose)
      rw [old] at a
      obtain ⟨m,var_sub⟩ := a yes.choose_spec
      exact union_subset (insert_subset (mem_union_left _ m) prev) (var_sub.trans subset_union_right)
    exact prev

theorem var_lemma_3_2 (hk : 0 < k) {B : ℕ} (pos : 0 < b) (size : b ≤ B*d) (r : ℕ) :
    ∃ E : Finset (Tape V d k), 2^r*E.card ≤ k*Fintype.card (Tape V d k) ∧
      (∀ t : Tape V d k, Emulator X.G (selectedScan X.G X.W f k b d (full hd t))
        (undirected X.W) f (2*k-1)) ∧
      ∀ t ∉ E, selectedScan X.G X.W f k b d (full hd t) ⊆ var_span X f b hd t ∪ var_shortcuts X f b hd t ∧
        (var_shortcuts X f b hd t).card ≤ ∑ i : Fin k, 2*(2*(var_span X f b hd t).card*B^i.val+r) := by
  let E := fun i : Fin k => var_tooMany X f b hd i B r
  refine ⟨univ.biUnion E,?_,fun t => selectedStretch _ _ _ _ _ _ hk _,fun a ha =>
    ⟨var_contains X f b hd a [] X.order rfl (empty_subset _),?_⟩⟩
  · refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin k))) =>
      var_excess X f b hd i pos size r)
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro i hi
  apply card_image_le.trans
  exact le_of_not_gt (fun gt => ha (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,gt⟩⟩))
end
end VFTEmulators.Length
