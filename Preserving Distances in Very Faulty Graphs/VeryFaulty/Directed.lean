import VeryFaulty.WeightedUpper
import Mathlib.Data.Finset.Powerset

namespace VeryFaulty.Weighted.Directed
open Finset
abbrev Arcs (V : Type) := Finset (V × V)
abbrev Path {V : Type} := @Route V (V × V) Prod.mk
variable {V : Type} {G T H : Arcs V} {w : V × V → ℝ} {s u v t : V} {d : D}

/-- Ordinary directed preserver specification, including disconnected demands. -/
def DPsub (G H : Arcs V) (w : V × V → ℝ) (P : Arcs V) : Prop :=
  H ⊆ G ∧ ∀ ⦃x y⦄, (x,y) ∈ P → ∀ r, Within Prod.mk G w x y r → Within Prod.mk H w x y r

def Budget (n m : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V = n → ∀ (G : Arcs V) (w : V × V → ℝ),
  (∀ i ∈ G, 0 ≤ w i) → ∀ P : Arcs V, P.card ≤ n →
    ∃ H, DPsub G H w P ∧ H.card ≤ m

theorem existsBudget (n : ℕ) : ∃ m, Budget n m := by
  refine ⟨n*n,?_⟩
  intro V inst hn G w _ P _
  exact ⟨G,⟨Subset.refl _,fun _ _ _ _ h => h⟩,by simpa [hn] using card_le_univ G⟩

noncomputable def DP (n : ℕ) : ℕ := by classical exact Nat.find (existsBudget n)
theorem budget (n : ℕ) : Budget n (DP n) := by classical exact Nat.find_spec (existsBudget n)

variable [DecidableEq V]

theorem split_arc (p : Path T w s t d) (f : V × V) :
    Path (T.erase f) w s t d ∨
    ∃ b c, Path T w s f.1 b ∧ Path T w f.2 t c ∧ d = b + len (w f) + c := by
  induction p with
  | nil => exact .inl .nil
  | @step x y a q h ih =>
    by_cases hf : f = (x,y)
    · subst f; exact .inr ⟨a,0,q,.nil,by rw [add_zero]⟩
    rcases ih with p | ⟨b,c,r,l,hd⟩
    · exact .inl (p.step (mem_erase.mpr ⟨Ne.symm hf,h⟩))
    · exact .inr ⟨b,_,r,l.step h,by rw [hd,add_assoc]⟩

/-- On each surviving base arc one can use the optimal prefix through
its head or the optimal suffix through its tail. Otherwise an optimal
walk traverses the same strictly positive arc twice. -/
theorem alternatives (hw : ∀ i ∈ T, 0 ≤ w i) (f : V × V) (hf : f ∈ T)
    (p : Best Prod.mk G T w s t d) (sub : T ⊆ G) (essential : ∀ i ∈ T, ¬ Path (T.erase i) w s t d)
    (he : (u,v) ∈ T.erase f) :
    (∃ a, Best Prod.mk G (T.erase f) w s v a) ∨
    (∃ c, Best Prod.mk G (T.erase f) w u t c) := by
  obtain ⟨hne,huv⟩ := mem_erase.mp he
  rcases split_arc p.1 (u,v) with bad|⟨a,c,r,l,hd⟩
  · exact (essential _ huv bad).elim
  change Path T w s u a at r
  change Path T w v t c at l
  rcases split_arc r f with r'|⟨a₁,a₂,r₁,r₂,ha⟩
  · left
    refine ⟨_,r'.step he,?_⟩
    intro b q
    apply (add_le_add_iff_right c).mp
    rw [← hd]
    exact p.2 (q.join (l.mono sub))
  rcases split_arc l f with l'|⟨c₁,c₂,l₁,l₂,hc⟩
  · right
    refine ⟨_,(Route.step .nil he).join l',?_⟩
    intro b q
    apply (add_le_add_iff_left a).mp
    rw [zero_add,← add_assoc,← hd]
    exact p.2 ((r.mono sub).join q)
  have h := p.2 (((r₁.step (show (f.1,f.2) ∈ T from hf)).join l₂).mono sub)
  rw [hd,ha,hc] at h
  have hv : 0 < a₂ + len (w (u,v)) + (c₁ + len (w f)) :=
    add_pos (add_pos_of_nonneg_of_pos (r₂.nonneg hw) (positive (hw _ huv)))
      (add_pos_of_nonneg_of_pos (l₁.nonneg hw) (positive (hw _ hf)))
  have hlt := lt_add_of_pos_right (a₁ + len (w f)) hv
  exfalso; apply (not_lt_of_ge h)
  simpa only [add_assoc,Prod.mk.eta] using (add_lt_add_iff_right c₂).mpr hlt

def Detour (G T : Arcs V) (f : V × V) (w : V × V → ℝ) (s t : V) (d : D) : Prop :=
  ∃ x y a b c, Path (T.erase f) w s x a ∧ Path (G \ T) w x y b ∧
    Path (T.erase f) w y t c ∧ a+b+c ≤ d


theorem detour (hw : ∀ i ∈ T, 0 ≤ w i) (f : V × V) (hf : f ∈ T)
    (p : Best Prod.mk G T w s t d) (sub : T ⊆ G)
    (essential : ∀ i ∈ T, ¬ Path (T.erase i) w s t d)
    {a : D} (q : Path (G.erase f) w s t a) : Detour G T f w s t a := by
  have aux {z b} (r : Path (G.erase f) w s z b) :
      (∃ x l m, Path (T.erase f) w s x l ∧ Path (G \ T) w x z m ∧ l+m ≤ b) ∨
      (∀ ⦃c⦄, Path (G.erase f) w z t c → Detour G T f w s t (b+c)) := by
    induction r with
    | nil => exact .inl ⟨s,0,0,.nil,.nil,by simp⟩
    | @step u v b r he ih =>
      rcases ih with ⟨x,l,m,r₁,r₂,hcost⟩ | ih
      · by_cases ht : (u,v) ∈ T
        · have he' := mem_erase.mpr ⟨(mem_erase.mp he).1,ht⟩
          rcases alternatives hw f hf p sub essential he' with ⟨k,r₃,hk⟩ | ⟨k,r₃,hk⟩
          · exact .inl ⟨v,k,0,r₃,.nil,by rw [add_zero]; exact hk ((r.step he).mono (erase_subset _ _))⟩
          · right
            intro c q'
            refine ⟨x,u,l,m,k,r₁,r₂,r₃,?_⟩
            rw [add_assoc b]
            apply add_le_add hcost
            simpa only [zero_add] using hk (((Route.step .nil he).join q').mono (erase_subset _ _))
        · exact .inl ⟨x,l,_,r₁,r₂.step (mem_sdiff.mpr ⟨(mem_erase.mp he).2,ht⟩),
            by rw [← add_assoc]; exact add_le_add_left hcost _⟩
      · right
        intro c q'
        simpa only [zero_add,add_assoc] using ih ((Route.step .nil he).join q')
  rcases aux q with ⟨x,l,m,r₁,r₂,hcost⟩ | h
  · exact ⟨x,t,l,m,0,r₁,r₂,.nil,by simpa⟩
  · simpa using h .nil

variable [Fintype V]

theorem minimal_base (hw : ∀ i ∈ G, 0 ≤ w i) (r : Path G w s t d) :
    ∃ T ⊆ G, T.card < Fintype.card V ∧ ∃ a, Best Prod.mk G T w s t a ∧
      ∀ i ∈ T, ¬ Path (T.erase i) w s t a := by
  classical
  obtain ⟨S,hs,hc,ho⟩ := tree Prod.mk G w hw s
  obtain ⟨a,q,hq⟩ := ho r
  let good := S.powerset.filter fun T => Path T w s t a
  have hg : S ∈ good := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),q⟩
  obtain ⟨T,ht,hmin⟩ := good.exists_min_image Finset.card ⟨_,hg⟩
  have st := mem_powerset.mp (mem_filter.mp ht).1
  refine ⟨T,st.trans hs,(hmin S hg).trans_lt hc,a,⟨(mem_filter.mp ht).2,hq⟩,?_⟩
  intro i hi h
  exact (card_erase_lt_of_mem hi).not_ge (hmin _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans st),h⟩))

theorem detour_pair (hw : ∀ i ∈ G, 0 ≤ w i) (p : Best Prod.mk G T w s t d) (sub : T ⊆ G)
    (essential : ∀ i ∈ T, ¬ Path (T.erase i) w s t d)
    (f : V × V) : ∃ z : V × V, f ∈ T → ∀ H : Arcs V, DPsub (G \ T) H w {z} →
      ∀ ⦃a⦄, Path (G.erase f) w s t a →
      ∃ b, Path ((T ∪ H).erase f) w s t b ∧ (ofLex b).1 ≤ (ofLex a).1 := by
  by_cases hf : f ∈ T
  · by_cases hr : ∃ a, Path (G.erase f) w s t a
    · obtain ⟨a,r⟩ := hr
      obtain ⟨b,q,hq⟩ := shortest (fun i hi => hw i (erase_subset _ _ hi)) r
      obtain ⟨x,y,l,m,k,r₁,r₂,r₃,hcost⟩ := detour (fun i hi => hw i (sub hi)) f hf p sub essential q
      refine ⟨(x,y),?_⟩
      intro _ H hh a' r'
      obtain ⟨m',q',hm'⟩ := hh.2 (mem_singleton_self _) (ofLex m).1 ⟨m,r₂,le_rfl⟩
      have subH : H ⊆ (T ∪ H).erase f := by
        intro j hj
        exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp (hh.1 hj)).2 (he ▸ hf),mem_union_right _ hj⟩
      have subT : T.erase f ⊆ (T ∪ H).erase f := erase_subset_erase _ subset_union_left
      refine ⟨_,((r₁.mono subT).join (q'.mono subH)).join (r₃.mono subT),?_⟩
      exact le_trans (show (ofLex l).1 + (ofLex m').1 + (ofLex k).1 ≤
        (ofLex l).1 + (ofLex m).1 + (ofLex k).1 from
        add_le_add_left (add_le_add_right hm' _) _) (project (hcost.trans (hq r')))
    · exact ⟨(s,t),fun _ _ _ a r => (hr ⟨a,r⟩).elim⟩
  · exact ⟨(s,t),fun h => (hf h).elim⟩

/-- Lemma 4.5, explicit additive n-1 term. -/
theorem lemma45 (G : Arcs V) (w : V × V → ℝ) (hw : ∀ i ∈ G, 0 ≤ w i) (s t : V) :
    ∃ H, FT Prod.mk G H w {(s,t)} 1 ∧
      H.card ≤ Fintype.card V - 1 + DP (Fintype.card V) := by
  by_cases hr : ∃ d, Path G w s t d
  · obtain ⟨d,r⟩ := hr
    obtain ⟨T,sub,hcard,a,hbest,hess⟩ := minimal_base hw r
    choose demand hd using detour_pair hw hbest sub hess
    obtain ⟨H,hH,hc⟩ := budget _ V rfl (G \ T) w (fun i hi => hw i (sdiff_subset hi))
      (T.image demand) (card_image_le.trans hcard.le)
    have hsub : T ∪ H ⊆ G := union_subset sub (hH.1.trans sdiff_subset)
    refine ⟨T ∪ H,⟨hsub,?_⟩,(card_union_le _ _).trans (by omega)⟩
    intro F _ hc x y hp b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp hp)
    refine ⟨fun ⟨d,p,h⟩ => ⟨d,p.mono (sdiff_subset_sdiff hsub (Subset.refl _)),h⟩,?_⟩
    rintro ⟨c,p,hp⟩
    by_cases dis : Disjoint T F
    · have hT : T ⊆ (T ∪ H) \ F :=
        fun _ hi => mem_sdiff.mpr ⟨mem_union_left _ hi,disjoint_left.mp dis hi⟩
      exact ⟨_,hbest.1.mono hT,(project (hbest.2 (p.mono sdiff_subset))).trans hp⟩
    obtain ⟨i,hi,hf⟩ := not_disjoint_iff.mp dis
    have eq : F = {i} := by
      ext j
      exact ⟨fun hj => mem_singleton.mpr (card_le_one.mp hc j hj i hf),fun hj =>
        (mem_singleton.mp hj).symm ▸ hf⟩
    rw [eq,sdiff_singleton_eq_erase] at p ⊢
    have ok : DPsub (G \ T) H w {demand i} :=
      ⟨hH.1, fun _ _ hij => hH.2 ((mem_singleton.mp hij).symm ▸ mem_image_of_mem demand hi)⟩
    obtain ⟨a',p',ha'⟩ := hd i hi H ok p
    exact ⟨_,p',ha'.trans hp⟩
  · refine ⟨∅,⟨empty_subset _,?_⟩,by simp⟩
    intro F _ _ x y hp b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp hp)
    exact ⟨fun ⟨a,p,_⟩ => (hr ⟨a,p.mono (sdiff_subset.trans (empty_subset _))⟩).elim,
      fun ⟨a,p,_⟩ => (hr ⟨a,p.mono sdiff_subset⟩).elim⟩

theorem linear (n : ℕ) (hn : 0 < n) : n-1 ≤ DP n := by
  let s : Fin n := ⟨0,hn⟩
  let G := (univ.erase s).image fun i => (s,i)
  obtain ⟨H,hH,hc⟩ := budget n (Fin n) (Fintype.card_fin n) G (fun _ => 0)
    (fun _ _ => le_rfl) G (card_image_le.trans (by simp))
  have sub : G ⊆ H := by
    rintro ⟨u,v⟩ h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨b,q,_⟩ := hH.2 h 0 ⟨_,Route.step .nil h,by change (0 : ℝ) + 0 ≤ 0; simp⟩
    have last {j a} (r : Path H (fun _ => 0) s j a) : j = s ∨ (s,j) ∈ H := by
      cases r with
      | nil => exact .inl rfl
      | step _ he =>
        obtain ⟨_,_,heq⟩ := mem_image.mp (hH.1 he)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
        exact .inr he
    exact (last q).resolve_left (mem_erase.mp hi).1
  have hg : G.card = n-1 := by
    unfold G; rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    simp
  exact hg ▸ (card_le_card sub).trans hc

theorem upper (G : Arcs V) (w : V × V → ℝ) (hw : ∀ i ∈ G, 0 ≤ w i) (s t : V) :
    ∃ H, FT Prod.mk G H w {(s,t)} 1 ∧ H.card ≤ 2*DP (Fintype.card V) := by
  obtain ⟨H,hh,hc⟩ := lemma45 G w hw s t
  have := linear (Fintype.card V) (Fintype.card_pos_iff.mpr ⟨s⟩)
  exact ⟨H,hh,by omega⟩
end VeryFaulty.Weighted.Directed
