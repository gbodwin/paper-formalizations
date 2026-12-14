import OnlineReachabilityPreservers.RaffleReturn

/-! Use every path's own partition, without copying a shared vertex
when its incident paths read different numbers of colors. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {V I Ω T : Type*} [DecidableEq V] [Fintype V] [Fintype I]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List V}
  {j : T → I} {x y : T → V} {k : ℕ}


variable [LinearOrder I] (Z : I → Finset V) (f : V → Ω)

def pieces (rows : I → List V) (Z : I → Finset V) (c : ∀ i, Ω → Fin (q i)) (f : V → Ω)
    (s : Σₗ i, Fin (q i)) :=
  (rows s.fst).filter fun a => decide (a ∈ Z s.fst ∧ c s.fst (f a) = s.snd)

omit [Fintype V] [Fintype I] [LinearOrder I] in
theorem mem {s : Σₗ i, Fin (q i)} {a : V} (on : a ∈ pieces rows Z c f s) :
    a ∈ Z s.fst ∧ c s.fst (f a) = s.snd :=
  of_decide_eq_true (List.mem_filter.mp on).2

theorem legal (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (ok : Compatible rows j x y k c)
    (away : ∀ t, x t ∈ Z (j t) → c (j t) (f (x t)) ≠ c (j t) (f (y t))) :
    BridgeFree (Before (pieces rows Z c f)) k := by
  let G := listPiecePrecedenceGraph (pieces rows Z c f)
  let J := Σₗ i, Fin (q i)
  have lift {s : J} {a b} (step : Before (pieces rows Z c f) s a b) :
      Before rows s.fst a b := listBefore_of_sublist (paths := fun p : J => rows p.fst)
        (cut := pieces rows Z c f) (i := s) (ss s.fst) List.filter_sublist step
  have edgewise {a b} (h : Edge G a b) :
      ∃ i, Allowed rows j x y i a b ∧ c i (f a) = c i (f b) := by
    obtain ⟨s,e⟩ := listPiecePrecedenceGraph_edge.mp h
    obtain ⟨za,ha⟩ := mem Z f e.1
    have same := ha.trans (mem Z f e.2.1).2.symm
    refine ⟨s.fst,⟨lift e,?_⟩,same⟩
    rintro ⟨t,ht,rfl,rfl⟩
    exact away t (ht.symm ▸ za) (by rw [ht]; exact same)
  have eq {s t : J} {a b} (h : s.fst = t.fst)
      (sa : a ∈ pieces rows Z c f s) (tb : b ∈ pieces rows Z c f t)
      (same : c s.fst (f b) = c s.fst (f a)) : s = t := by
    obtain ⟨i,d⟩ := s
    obtain ⟨l,e⟩ := t
    change i = l at h
    subst l
    exact congrArg (fun v => (⟨i,v⟩ : J)) ((mem Z f sa).2.symm.trans
      (same.symm.trans (mem Z f tb).2))
  refine bridgeFree_of_disjoint_split_of_no_backward_returns G id free
    (fun s : J => s.fst) (fun _ _ _ h => lift h)
    (fun i _ _ e => listPiecePrecedenceGraph_edge.mpr ⟨i,e⟩)
    (fun _ _ _ diff h a b => diff (eq h a b rfl)) ?_
  intro s t a b diff h sa tb ab back
  exact diff (eq h sa tb (propagate ok f (fun _ _ h => edgewise h) ab
    (d := 0) (target_mem_reachIn ..) back (by omega)))

omit [Fintype V] [Fintype I] [LinearOrder I] in
theorem lengths (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, Z i ⊆ (rows i).toFinset)
    (c : ∀ i, Ω → Fin (q i)) (s : Σₗ i, Fin (q i)) :
    (pieces rows Z c f s).length = load (Z s.fst) (c s.fst ∘ f) s.snd := by
  rw [← List.toFinset_card_of_nodup (show (pieces rows Z c f s).Nodup from
    List.filter_sublist.nodup (ss s.fst))]
  unfold load
  congr 1
  ext a
  simp only [List.mem_toFinset,pieces,List.mem_filter,decide_eq_true_eq,mem_filter,Function.comp_apply]
  exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub _ h.1),h⟩⟩

omit [Fintype V] [LinearOrder I] in
theorem count (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, Z i ⊆ (rows i).toFinset)
    (c : ∀ i, Ω → Fin (q i)) :
    (∑ s, (pieces rows Z c f s).length) = ∑ i, (Z i).card := by
  change (∑ s : Σ i, Fin (q i), (pieces rows Z c f s).length) = _
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => (sum_congr rfl fun b _ =>
    lengths Z f ss sub c ⟨i,b⟩).trans (total (Z i) (c i ∘ f))

end OnlineReachabilityPreservers.Raffle
