import LocalError.FourMap
namespace LocalError.Pairwise
open SimpleGraph Finset Network Ordered DP
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {N : Network V} {s t : V}

structure Split (G : SimpleGraph V) (s t : V) where
  pivot : V
  front : G.Walk s pivot
  rest : G.Walk pivot t

def splitAt (H : Finset (Sym2 V)) {s t : V} (p : G.Walk s t) (m : ℕ) : Split G s t :=
  match p with
  | .nil => ⟨_,.nil,.nil⟩
  | @Walk.cons _ _ s v _ a q =>
    if toll H s v ≤ m then
      let C := splitAt H q (m - toll H s v)
      ⟨C.pivot,.cons a C.front,C.rest⟩
    else ⟨s,.nil,.cons a q⟩

theorem split_spec (H : Finset (Sym2 V)) (p : N.G.Walk s t) (m : ℕ)
    (hm : m < missing H p) :
    let C := splitAt H p m
    p = C.front.append C.rest ∧ missing H C.front = m ∧
      ∃ j, N.G.Adj C.pivot j ∧ s(C.pivot,j) ∉ H ∧ s(C.pivot,j) ∈ p.edges := by
  induction p generalizing m with
  | nil => simp at hm
  | @cons s v t a q ih =>
    rw [toll_eq] at hm
    rw [splitAt]
    by_cases hh : toll H s v ≤ m
    · rw [ite_eq_left hh]
      obtain ⟨he,hc,j,hj,hn,hw⟩ := ih (m-toll H s v) (by omega)
      dsimp only
      refine ⟨by rw [Walk.cons_append,← he],by rw [toll_eq,hc]; omega,j,hj,hn,by simp [hw]⟩
    rw [ite_eq_right hh]
    have hn : s(s,v) ∉ H := by intro he; simp [toll,he] at hh
    have hm0 : m = 0 := by simp [toll,hn] at hh; omega
    exact ⟨rfl,by simp [hm0],v,a,hn,by simp⟩

variable [Fintype V]
def nearSet [DecidableRel G.Adj] (w : Sym2 V → ℚ) (H : Finset (Sym2 V))
    (W : ℚ) (p : G.Walk s t) :=
  p.support.toFinset.biUnion fun y =>
    univ.filter (fun v => G.Adj y v ∧ s(y,v) ∈ H ∧ w s(y,v) ≤ W)

variable [DecidableRel N.G.Adj] {w : Sym2 V → ℚ} {H : Finset (Sym2 V)}
theorem near_spec (hw : ∀ e, (w e : ℝ) = N.w e) (W : ℚ) (p : N.G.Walk s t) (v : V) :
    v ∈ nearSet w H W p ↔ N.Attached H p v (W : ℝ) := by
  constructor
  · intro h
    obtain ⟨y,hy,hv⟩ := mem_biUnion.mp h
    obtain ⟨a,hm,hc⟩ := (mem_filter.mp hv).2
    have he := List.mem_toFinset.mp hy
    refine ⟨y,p.takeUntil y he,p.dropUntil y he,(p.take_spec he).symm,a,hm,?_⟩
    rw [← hw]
    exact_mod_cast hc
  intro h
  obtain ⟨y,l,r,rfl,a,hm,hc⟩ := h
  refine mem_biUnion.mpr ⟨y,List.mem_toFinset.mpr ((l.mem_support_append_iff r).mpr
    (.inl l.end_mem_support)),mem_filter.mpr ⟨mem_univ _,a,hm,?_⟩⟩
  rw [← hw] at hc
  exact_mod_cast hc

end LocalError.Pairwise
