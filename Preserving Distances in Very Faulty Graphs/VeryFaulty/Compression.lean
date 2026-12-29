import VeryFaulty.Selector

/-! Scaling DP without any regularity assumption. Fix a set of visible
vertices. Each shortcut may use arbitrary invisible arcs but only its own
named visible arc. Thus lifting a solution need not restore other visible arcs. -/
namespace VeryFaulty.Weighted.Directed.Compression
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]
  (G : Arcs V) (S : Finset V) (w : V × V → ℝ)

def free : Arcs V := G.filter fun z => z.1 ∉ S ∨ z.2 ∉ S
def name (z : ↥S × ↥S) : V × V := (z.1.val,z.2.val)
def allowed (z : ↥S × ↥S) := G.filter fun e => e ∈ free G S ∨ e = name S z
def possible (z : ↥S × ↥S) := ∃ d, Path (allowed G S z) w z.1.val z.2.val d

noncomputable def graph : Arcs ↥S := by
  classical
  exact univ.filter (possible G S w)

theorem has (hw : ∀ i ∈ G, 0 ≤ w i) (z : ↥S × ↥S) :
    ∃ a : ℝ, 0 ≤ a ∧ (z ∈ graph G S w →
      Travel (allowed G S z) w z.1.val z.2.val a ∧
      ∀ ⦃d⦄, Path (allowed G S z) w z.1.val z.2.val d → a ≤ (ofLex d).1) := by
  classical
  by_cases hz : z ∈ graph G S w
  · obtain ⟨_,p⟩ := (mem_filter.mp hz).2
    have hn : ∀ i ∈ allowed G S z, 0 ≤ w i := fun _ h => hw _ (mem_filter.mp h).1
    obtain ⟨d,q,hq⟩ := shortest hn p
    exact ⟨_,project (q.nonneg hn),fun _ => ⟨⟨_,q,rfl⟩,fun _ r => project (hq r)⟩⟩
  exact ⟨0,le_rfl,fun h => (hz h).elim⟩

variable (hw : ∀ i ∈ G, 0 ≤ w i)
noncomputable def wt (z : ↥S × ↥S) := (has G S w hw z).choose

theorem singleStep {x y : ↥S} {d : D} (p : Path (allowed G S (x,y)) w x.val y.val d) :
    (x,y) ∈ graph G S w ∧ wt G S w hw (x,y) ≤ (ofLex d).1 := by
  classical
  have h : (x,y) ∈ graph G S w := mem_filter.mpr ⟨mem_univ _,d,p⟩
  exact ⟨h,((has G S w hw _).choose_spec.2 h).2 p⟩

theorem compress (s t : ↥S) {d : D} (p : Path G w s.val t.val d) :
    Within Prod.mk (graph G S w) (wt G S w hw) s t (ofLex d).1 := by
  have aux {x : V} {a : D} (r : Path G w s.val x a) :
      (∀ z : ↥S, z.val = x → Within Prod.mk (graph G S w) (wt G S w hw) s z (ofLex a).1) ∧
      ∃ z : ↥S, ∃ b c, Path (graph G S w) (wt G S w hw) s z b ∧
        Path (free G S) w z.val x c ∧ (ofLex b).1 + (ofLex c).1 ≤ (ofLex a).1 := by
    induction r with
    | nil =>
      refine ⟨?_,s,0,0,.nil,.nil,?_⟩
      · intro z hz
        have he : z = s := Subtype.ext hz
        subst z; exact ⟨0,.nil,le_rfl⟩
      · change (0 : ℝ)+0 ≤ 0; simp
    | @step x y a r he ih =>
      obtain ⟨h, z,b,c,q,l,hc⟩ := ih
      have reach (v : ↥S) (hy : v.val = y) :
          Within Prod.mk (graph G S w) (wt G S w hw) s v (ofLex (a+len (w (x,y)))).1 := by
        subst y
        change ∃ m, Path (graph G S w) (wt G S w hw) s v m ∧
          (ofLex m).1 ≤ (ofLex a).1 + w (x,v.val)
        by_cases hx : x ∈ S
        · let u : ↥S := ⟨x,hx⟩
          obtain ⟨m,p',hm⟩ := h u rfl
          have e : (x,v.val) ∈ allowed G S (u,v) := mem_filter.mpr ⟨he,.inr rfl⟩
          obtain ⟨e',hl⟩ := singleStep G S w hw (x := u) (y := v) (Route.step .nil e)
          change wt G S w hw (u,v) ≤ (0 : ℝ) + w (x,v.val) at hl
          rw [zero_add] at hl
          exact ⟨_,p'.step e',add_le_add hm hl⟩
        · have inc : free G S ⊆ allowed G S (z,v) :=
            fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,.inl h⟩
          have e : (x,v.val) ∈ free G S := mem_filter.mpr ⟨he,.inl hx⟩
          obtain ⟨e',hl⟩ := singleStep G S w hw (x := z) (y := v) ((l.step e).mono inc)
          change wt G S w hw (z,v) ≤ (ofLex c).1 + w (x,v.val) at hl
          exact ⟨_,q.step e',show (ofLex b).1 + wt G S w hw (z,v) ≤ _ by linarith⟩
      refine ⟨reach,?_⟩
      by_cases hy : y ∈ S
      · obtain ⟨m,p',hm⟩ := reach ⟨y,hy⟩ rfl
        exact ⟨_,m,0,p',.nil,by change (ofLex m).1 + 0 ≤ _; rwa [add_zero]⟩
      · have e : (x,y) ∈ free G S := mem_filter.mpr ⟨he,.inr hy⟩
        refine ⟨z,b,_,q,l.step e,?_⟩
        change (ofLex b).1 + ((ofLex c).1 + w (x,y)) ≤ (ofLex a).1 + w (x,y)
        linarith
  exact (aux p).1 t rfl

def expand (K : Arcs ↥S) := free G S ∪ (K.image (name S) ∩ G)

omit [Fintype V] in
theorem expand_sub (K : Arcs ↥S) : expand G S K ⊆ G := union_subset (filter_subset _ _) inter_subset_right

theorem lift {K : Arcs ↥S} (sub : K ⊆ graph G S w) {s t : ↥S} {d : D}
    (p : Path K (wt G S w hw) s t d) :
    Travel (expand G S K) w s.val t.val (ofLex d).1 := by
  induction p with
  | nil => exact .nil
  | @step x y a _ he ih =>
    have entry := ((has G S w hw _).choose_spec.2 (sub he)).1
    obtain ⟨c,r,hc⟩ := entry
    have inc : allowed G S (x,y) ⊆ expand G S K := by
      intro z hz
      obtain ⟨h,hz⟩ := mem_filter.mp hz
      rcases hz with h' | rfl
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_image_of_mem (name S) he,h⟩)
    exact ih.join ⟨_,r.mono inc,hc⟩

theorem local_preserver {n : ℕ} (hs : S.card = n) (P : Arcs V) (hp : P.card ≤ n)
    (visible : ∀ e ∈ P, e.1 ∈ S ∧ e.2 ∈ S)
    (hw' : ∀ i ∈ G, 0 ≤ w i) :
    ∃ B : Arcs V, B.card ≤ DP n ∧ ∃ H : Arcs V, DPsub G H w P ∧
      ∀ z ∈ H, z.1 ∈ S → z.2 ∈ S → z ∈ B := by
  let Q := (univ : Arcs ↥S).filter fun z => name S z ∈ P
  have hq : Q.card ≤ n := by
    apply le_trans _ hp
    apply card_le_card_of_injOn (name S)
    · exact fun _ h => (mem_filter.mp h).2
    exact fun _ _ _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  obtain ⟨K,pk,ck⟩ := budget n ↥S (by simpa) (graph G S w) (wt G S w hw')
    (fun z _ => (has G S w hw' z).choose_spec.1) Q hq
  refine ⟨K.image (name S),card_image_le.trans ck,expand G S K,⟨expand_sub _ _ _,?_⟩,?_⟩
  · rintro x y he r ⟨d,p,hp⟩
    have hh := visible _ he
    let u : ↥S := ⟨x,hh.1⟩
    let v : ↥S := ⟨y,hh.2⟩
    have huv : (u,v) ∈ Q := mem_filter.mpr ⟨mem_univ _,he⟩
    obtain ⟨c,q,hc⟩ := pk.2 huv _ (compress G S w hw' u v p)
    obtain ⟨b,l,hb⟩ := lift G S w hw' pk.1 q
    exact ⟨_,l,hb.le.trans (hc.trans hp)⟩
  · intro z hz h₁ h₂
    rcases mem_union.mp hz with h|h
    · exact ((mem_filter.mp h).2.elim (fun h => h h₁) (fun h => h h₂)).elim
    · exact (mem_inter.mp h).1

end VeryFaulty.Weighted.Directed.Compression
