import OnlineReachabilityPreservers.TerminalSchedule

/-! Implement the chosen tags by copies, using the original entrance
relations and ranks on the selected support. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalSequence
open Detour Finset TerminalCut WindowPair
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {p n T h : ℕ} {outer rows : Fin p → List (Fin n)}

def price (h T : ℕ) := RankSchedule.budget (depth h) T * 5^(depth h+1)

def Select (q H C : ℕ) := ∀ {n M p : ℕ} (sets : Fin n → Finset (Fin p)) (A : Fin n → Fin q → Fin p → ℕ)
    (B : Fin n → Fin p → ℕ) (_ : ∀ v j, Ordered (sets v) (A v j) (B v))
    (_ : ∀ v i, B v i ≤ rank (sets v) i)
    (_ : 0 < n) (_ : n ≤ M) (_ : (∑ v, (sets v).card) = M)
    (_ : ∀ v, (sets v).card/(M/n) < H),
    ∃ W ≥ M/n, ∃ (size : Fin n → ℕ) (u : Fin n → Finset (Fin p)) (tag : Fin n → Fin p → ℕ),
      (∑ v, size v)*W ≤ 4*M ∧ M ≤ C * ∑ v, (u v).card ∧
      (∀ v, u v ⊆ sets v) ∧ (∀ v, ∀ i ∈ u v, tag v i < size v) ∧
      (∀ v j, ((u v).filter fun i => tag v i = j).card ≤ W) ∧
      (∀ v, Separate (sets v) (u v) (tag v) (B v)) ∧
      (∀ v j, Separate (sets v) (u v) (tag v) (A v j))

/-- Uniformly bounded groups of labels give a family of copies. A cycle
gap of g+2 makes the last g possible internal indices unnecessary. -/
theorem realize {H C g : ℕ} (strategy : Select (depth h) H C) (safe : NoCycle rows g)
    (ss : ∀ i, (outer i).Nodup) (inside : ∀ i, (rows i).Sublist (outer i))
    (free : HalfBridgeFree (Before outer) (h+g+4))
    (cut : ∀ t, tested h t → Reserved outer rows t)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length)
    (limit : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card / ((∑ i, (rows i).length)/n)
      < H) :
    ∃ D ≥ (∑ i, (rows i).length)/n, ∃ (size : Fin n → ℕ)
      (copies : Fin p → List (Σₗ v : Fin n, Fin (size v))),
      (∀ i, ((copies i).map (fun z => z.fst)).Sublist (rows i)) ∧
      (∀ i, (copies i).Nodup) ∧ HalfBridgeFree (Before copies) (h+g+4) ∧
      (∀ z, (occurrences (fun i => (copies i).toFinset) z).card ≤ D) ∧
      (∑ i, (rows i).length) ≤ C*(∑ i, (copies i).length) ∧
      (∑ v, size v)*D ≤ 4*(∑ i, (rows i).length) := by
  have simple (i) := (inside i).nodup (ss i)
  let s (v : Fin n) := occurrences (fun i => (rows i).toFinset) v
  have mass : (∑ v, (s v).card) = ∑ i, (rows i).length := by
    unfold s
    rw [sum_occurrences]
    exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (simple i)
  let rankAt (t : ℕ) (v : Fin n) := score (s v) outer v t
  let A (v) (j : Fin (depth h)) := rankAt (2*(j.val+1)) v
  let B (v) := rankAt (2*(depth h+1)) v
  have order (v j) : Ordered (s v) (A v j) (B v) := by
    classical
    intro i
    refine ⟨min_le_min le_rfl ?_,min_le_left ..⟩
    apply Finset.sup_le
    intro R on
    obtain ⟨a,len,rest⟩ := (mem_filter.mp on).2
    exact le_sup (f := rank (s v)) (mem_filter.mpr ⟨mem_univ _,⟨a,by omega,rest⟩⟩)
  obtain ⟨D,wide,size,u,tag,room,pay,sub,bound,fit,largest,other⟩ :=
    strategy s A B order (fun _ _ => min_le_left ..) hn dense mass limit
  let W := Σₗ v : Fin n, Fin (size v)
  let project (z : W) := z.fst
  have available : ∃ v, (u v).Nonempty := by
    by_contra! h
    have empty (v) : (u v).card = 0 := card_eq_zero.mpr (h v)
    simp only [empty,sum_const_zero,mul_zero] at pay
    omega
  obtain ⟨v₀,i₀,h₀⟩ := available
  let fallback : W := ⟨v₀,tag v₀ i₀,bound v₀ i₀ h₀⟩
  let label (i : Fin p) (v : Fin n) : W :=
    if h : i ∈ u v then ⟨v,tag v i,bound v i h⟩ else fallback
  have eq (v i) (h : i ∈ u v) :
      label i v = (⟨v,tag v i,bound v i h⟩ : W) := dite_eq_left h
  let kept (i : Fin p) := (rows i).filter fun v => decide (i ∈ u v)
  let copies (i : Fin p) := (kept i).map (label i)
  have keptSub (i) : (kept i).Sublist (rows i) := List.filter_sublist
  have selected {i v} (h : v ∈ kept i) : i ∈ u v :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have proj (i) : (copies i).map project = kept i := by
    unfold copies
    rw [List.map_map]
    refine Eq.trans ?_ (List.map_id (kept i))
    apply List.map_congr_left
    intro v h
    rw [Function.comp_apply,eq v i (selected h)]
    rfl
  have projected (i) : ((copies i).map project).Sublist (rows i) := (proj i).symm ▸ keptSub i
  have nodup (i) : (copies i).Nodup := ((projected i).nodup (simple i)).of_map _
  have location {i} {z : W} (on : z ∈ copies i) :
      i ∈ u (project z) ∧ z.snd.val = tag (project z) i := by
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp on
    rw [eq v i (selected h)]
    exact ⟨selected h,rfl⟩
  have steps {i x y} (h : Before copies i x y) : Before rows i (project x) (project y) :=
    listBefore_of_sublist (simple i) (projected i) (listBefore_map project
      ((projected i).nodup (simple i)) h)
  have actual (v) : occurrences (fun i => (kept i).toFinset) v = u v := by
    ext i
    rw [mem_occurrences,List.mem_toFinset]
    simp only [kept,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp
      ((mem_occurrences (marks := fun i => (rows i).toFinset)).mp (sub v hi)),hi⟩⟩
  have count : (∑ v, (u v).card) = ∑ i, (copies i).length := by
    simp_rw [← actual]
    rw [sum_occurrences]
    apply sum_congr rfl
    intro i _
    exact (List.toFinset_card_of_nodup ((keptSub i).nodup (simple i))).trans
      (List.length_map (f := label i)).symm
  rw [count] at pay
  refine ⟨D,wide,size,copies,projected,nodup,?_,?_,?_,?_⟩
  · refine TerminalSequence.copies_free_spaced safe ss inside free (tested h)
      (fun j pos _ => covers h j pos (by omega)) cut project (fun {_ _ _} => steps) ?_
    intro R i z x y river late start same le k either enter top
    obtain ⟨hr,rx⟩ := location river
    obtain ⟨hi,iy⟩ := location late
    obtain ⟨hz,zy⟩ := location start
    rw [same] at hi iy hz zy
    have sep : Separate (s (project x)) (u (project x)) (tag (project x))
        (score (s (project x)) outer (project x) k) := by
      obtain ⟨j,jh,rfl⟩ := either
      rcases jh.eq_or_lt with rfl|lt
      · exact largest _
      exact other _ ⟨j,lt⟩
    obtain ⟨S,orderS,possible⟩ := enter
    have lower : rank (s (project x)) R ≤ score (s (project x)) outer (project x) k i := by
      classical
      refine le_min (predecessor_count_mono _ le) ?_
      exact (predecessor_count_mono _ orderS).trans
        (le_sup (f:=rank (s (project x))) (mem_filter.mpr ⟨mem_univ _,possible⟩))
    have link := sep hi hz hr (iy.symm.trans zy) (departure _ top) lower
    have sameVal := rx.trans (link.trans iy.symm)
    obtain ⟨v,j⟩ := x
    obtain ⟨w,l⟩ := y
    change w = v at same
    subst w
    exact congrArg (fun r : Fin (size v) => (⟨v,r⟩ : W)) (Fin.ext sameVal)
  · intro z
    refine (card_le_card ?_).trans (fit (project z) z.snd.val)
    intro i hi
    have loc := location (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (copies i).toFinset)).mp hi))
    exact mem_filter.mpr ⟨loc.1,loc.2.symm⟩
  · exact pay
  · exact room

theorem copies (ss : ∀ i, (outer i).Nodup) (inside : ∀ i, (rows i).Sublist (outer i))
    (free : HalfBridgeFree (Before outer) (h+4))
    (cut : ∀ t, tested h t → Reserved outer rows t)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length) (ht : 0 < T)
    (limit : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card / ((∑ i, (rows i).length)/n)
      < 2^RankSchedule.span (depth h) T (depth h+1)) :
    ∃ D ≥ (∑ i, (rows i).length)/n, ∃ (size : Fin n → ℕ)
      (copies : Fin p → List (Σₗ v : Fin n, Fin (size v))),
      (∀ i, ((copies i).map (fun z => z.fst)).Sublist (rows i)) ∧
      (∀ i, (copies i).Nodup) ∧ HalfBridgeFree (Before copies) (h+4) ∧
      (∀ z, (occurrences (fun i => (copies i).toFinset) z).card ≤ D) ∧
      (∑ i, (rows i).length) ≤ price h T*(∑ i, (copies i).length) ∧
      (∑ v, size v)*D ≤ 4*(∑ i, (rows i).length) := by
  have safe : NoCycle rows 0 := by
    intro i x y a edge back _ _ small
    have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero small)
    subst a
    cases back
    exact listBefore_ne edge rfl
  exact realize (h:=h) (C:=price h T) (H:=2^RankSchedule.span (depth h) T (depth h+1))
    (fun sets A B order top hn dense mass => RankSchedule.select sets A B order top hn dense mass ht)
    safe ss inside free cut hn dense limit

end OnlineReachabilityPreservers.TerminalSequence
