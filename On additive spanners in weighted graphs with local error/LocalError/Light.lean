import LocalError.Graph

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} {s t x : V} {H : Finset (Sym2 V)}

theorem cheapest (S : Finset V) (w : V → ℝ) (k : ℕ) :
    ∃ A ⊆ S, A.card ≤ k ∧ ∀ v ∈ S, v ∉ A → k ≤ A.card ∧ ∀ u ∈ A, w u ≤ w v := by
  induction k generalizing S with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ k ih =>
    by_cases h : S.Nonempty
    · obtain ⟨v,hv,hmin⟩ := exists_min_image S w h
      obtain ⟨A,hA,hn,hlo⟩ := ih (S.erase v)
      have hva : v ∉ A := fun ha => (mem_erase.mp (hA ha)).1 rfl
      refine ⟨insert v A,insert_subset hv (hA.trans (erase_subset _ _)),?_,?_⟩
      · rw [card_insert_of_notMem hva]
        omega
      intro b hb hba
      rw [mem_insert,not_or] at hba
      obtain ⟨hm,hw⟩ := hlo b (mem_erase.mpr ⟨hba.1,hb⟩) hba.2
      refine ⟨by rw [card_insert_of_notMem hva]; omega,?_⟩
      intro u hu
      rcases mem_insert.mp hu with rfl | h'
      · exact hmin b hb
      exact hw u h'
    · exact ⟨∅,by simp,by simp,fun v hv => (h ⟨v,hv⟩).elim⟩

def Light (N : Network V) (d : ℕ) (H : Finset (Sym2 V)) : Prop :=
  ∀ s t, N.G.Adj s t → s(s,t) ∉ H → ∃ A : Finset V, d ≤ A.card ∧
    ∀ x ∈ A, N.G.Adj s x ∧ s(s,x) ∈ H ∧ N.w s(s,x) ≤ N.w s(s,t)

theorem initLight (N : Network V) [Fintype V] (d : ℕ) :
    ∃ H, N.Valid H ∧ H.card ≤ Fintype.card V * d ∧ N.Light d H := by
  classical
  choose A hsub hcard hle using fun s : V =>
    cheapest (univ.filter (N.G.Adj s)) (fun t => N.w s(s,t)) d
  let F := fun s => (A s).image (fun t => s(s,t))
  let H := univ.biUnion F
  have inc (s t : V) (ht : t ∈ A s) : s(s,t) ∈ H :=
    mem_biUnion.mpr ⟨s,mem_univ _,mem_image_of_mem _ ht⟩
  refine ⟨H,?_,?_,?_⟩
  · intro e he
    obtain ⟨s,_,h⟩ := mem_biUnion.mp he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact N.G.mem_edgeSet.mpr (mem_filter.mp (hsub s ht)).2
  · apply card_biUnion_le.trans
    have h (s : V) : (F s).card ≤ d := card_image_le.trans (hcard s)
    simpa using sum_le_sum (s := univ) (fun s _ => h s)
  · intro s t a he
    obtain ⟨hc,hw⟩ := hle s t (mem_filter.mpr ⟨mem_univ _,a⟩) (fun h => he (inc s t h))
    exact ⟨A s,hc,fun x hx => ⟨(mem_filter.mp (hsub s hx)).2,inc s x hx,hw x hx⟩⟩

def missing (H : Finset (Sym2 V)) (p : N.G.Walk s t) : ℕ :=
  (p.edges.filter (fun e => decide (e ∉ H))).length

@[simp] theorem missing_nil : missing H (Walk.nil : N.G.Walk s s) = 0 := by simp [missing]
@[simp] theorem missing_append (p : N.G.Walk s x) (q : N.G.Walk x t) :
    missing H (p.append q) = missing H p + missing H q := by simp [missing]

theorem split_missing (p : N.G.Walk s t) (h : 0 < missing H p) :
    ∃ (u v : V) (a : N.G.Adj u v) (q : N.G.Walk s u) (r : N.G.Walk v t),
      p = q.append (.cons a r) ∧ s(u,v) ∉ H ∧ missing H p = missing H r + 1 := by
  induction p with
  | nil => simp at h
  | @cons s v t a p ih =>
    by_cases ha : s(s,v) ∈ H
    · have hm : missing H (.cons a p) = missing H p := by simp [missing,ha]
      obtain ⟨u,w,b,q,r,hp,hb,hr⟩ := ih (by rwa [hm] at h)
      exact ⟨u,w,b,.cons a q,r,by rw [hp,Walk.cons_append],hb,hm.trans hr⟩
    · exact ⟨_,_,a,.nil,p,rfl,ha,by simp [missing,ha]⟩

end LocalError.Network
