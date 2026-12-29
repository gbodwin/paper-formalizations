import VeryFaulty.Bridge
namespace VeryFaulty.Weighted
open Finset
variable {V A : Type} [DecidableEq A] {e : V → V → A} {G H T : Finset A}
  {w : A → ℝ} {s t : V}

/-- For each fault in a base subgraph, one fixed set of supplemental edges
must handle every real threshold. -/
def Handles (e : V → V → A) (G H : Finset A) (w : A → ℝ) (s t : V) (i : A) : Prop :=
  ∀ ⦃a⦄, Route e (G.erase i) w s t a → ∃ b, Route e (H.erase i) w s t b ∧ b ≤ a

theorem single (sub : H ⊆ G) (base : T ⊆ H)
    (best : ∀ ⦃a⦄, Route e G w s t a → ∃ b, Best e G T w s t b)
    (cover : ∀ i ∈ T, Handles e G H w s t i) : FT e G H w {(s,t)} 1 := by
  refine ⟨sub,?_⟩
  intro F _ hc x y hp r
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp hp)
  constructor
  · rintro ⟨a,p,hp⟩
    exact ⟨a,p.mono (sdiff_subset_sdiff sub (Subset.refl _)),hp⟩
  rintro ⟨a,p,hp⟩
  by_cases dis : Disjoint T F
  · have hT : T ⊆ H \ F :=
      fun _ hi => mem_sdiff.mpr ⟨base hi,disjoint_left.mp dis hi⟩
    have pg := p.mono sdiff_subset
    obtain ⟨b,q,hq⟩ := best pg
    exact ⟨b,q.mono hT,(project (hq pg)).trans hp⟩
  obtain ⟨i,hi,hf⟩ := not_disjoint_iff.mp dis
  have eq : F = {i} := by
    ext j
    exact ⟨fun hj => mem_singleton.mpr (card_le_one.mp hc j hj i hf),fun hj =>
      (mem_singleton.mp hj).symm ▸ hf⟩
  rw [eq,sdiff_singleton_eq_erase] at p ⊢
  obtain ⟨b,q,hq⟩ := cover i hi p
  exact ⟨b,q,(project hq).trans hp⟩

variable [Fintype V] [DecidableEq V] {E S U' : U V} {wt : Sym2 V → ℝ}

theorem extra (hw : ∀ i ∈ E, 0 ≤ wt i)
    (ss : S ⊆ E) (st : U' ⊆ E) (cs : Covers edge E S wt s) (ct : Covers edge E U' wt t)
    (i : Sym2 V) : ∃ J ⊆ E, J.card ≤ 1 ∧ ∀ H : U V, S ⊆ H → U' ⊆ H → J ⊆ H →
      Handles edge E H wt s t i := by
  by_cases hp : ∃ a, Route edge (E.erase i) wt s t a
  · obtain ⟨a,p⟩ := hp
    obtain ⟨d,q,hq⟩ := shortest (fun x hx => hw x (erase_subset _ _ hx)) p
    by_cases hs : Safe E S wt s t i
    · obtain ⟨b,l,hl⟩ := hs
      exact ⟨∅,empty_subset _,by simp,fun _ hh _ _ _ r =>
        ⟨b,l.mono (erase_subset_erase _ hh),hl (r.mono (erase_subset _ _))⟩⟩
    have hi : i ∈ E := by
      by_contra hn
      obtain ⟨b,r,hr⟩ := cs (q.mono (erase_subset _ _))
      exact hs ⟨b,by rw [erase_eq_of_notMem (fun h => hn (ss h))]; exact r,hr⟩
    obtain ⟨x,y,b,c,he,r,l,hbc⟩ := bridge hw hi ss st cs ct q hs
    refine ⟨{edge x y},singleton_subset_iff.mpr (mem_erase.mp he).2,by simp,?_⟩
    intro H hs' ht' hj a' p'
    have h : edge x y ∈ H.erase i := mem_erase.mpr ⟨(mem_erase.mp he).1,singleton_subset_iff.mp hj⟩
    exact ⟨_,((r.mono (erase_subset_erase _ hs')).step h).join
      (l.rev.mono (erase_subset_erase _ ht')),hbc.trans (hq p')⟩
  · exact ⟨∅,empty_subset _,by simp,fun _ _ _ _ a p => (hp ⟨a,p⟩).elim⟩

/-- Theorem 4.1, allowing zero weights, disconnected pairs and coincident terminals. -/
theorem theorem41 (E : U V) (wt : Sym2 V → ℝ) (hw : ∀ i ∈ E, 0 ≤ wt i) (s t : V) :
    ∃ H, FT edge E H wt {(s,t)} 1 ∧ H.card ≤ 3 * (Fintype.card V - 1) := by
  obtain ⟨S,ss,ns,cs⟩ := tree edge E wt hw s
  obtain ⟨T,st,nt,ct⟩ := tree edge E wt hw t
  choose J hj hcard hcover using extra hw ss st cs ct
  let H := S ∪ T ∪ S.biUnion J
  have hs : S ⊆ H := subset_union_left.trans subset_union_left
  have ht : T ⊆ H := subset_union_right.trans subset_union_left
  have hsub : H ⊆ E := union_subset (union_subset ss st) (biUnion_subset.mpr fun i _ => hj i)
  refine ⟨H,single hsub hs (fun _ p => cs p) (fun i hi =>
    hcover i H hs ht ((subset_biUnion_of_mem J hi).trans subset_union_right)),?_⟩
  have hc := card_biUnion_le_card_mul S J 1 (fun i _ => hcard i)
  exact (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) hc).trans (by omega))

/-- Pairwise union bound, also bounded by the actual input size. -/
theorem pairwise (E : U V) (wt : Sym2 V → ℝ) (hw : ∀ i ∈ E, 0 ≤ wt i)
    (P : Finset (V × V)) :
    ∃ H, FT edge E H wt P 1 ∧ H.card ≤ min E.card (P.card * (3 * (Fintype.card V - 1))) := by
  choose J hj hcard using fun z : V × V => theorem41 E wt hw z.1 z.2
  have sub : P.biUnion J ⊆ E := biUnion_subset.mpr fun z _ => (hj z).1
  refine ⟨_,⟨sub,?_⟩,le_min (card_le_card sub)
    (card_biUnion_le_card_mul P J _ (fun z _ => hcard z))⟩
  intro F hf hc s t hp r
  refine ⟨fun ⟨a,p,h⟩ => ⟨a,p.mono (sdiff_subset_sdiff sub (Subset.refl _)),h⟩,?_⟩
  intro p
  obtain ⟨d,q,hq⟩ := ((hj (s,t)).2 hf hc (mem_singleton_self _) r).mpr p
  exact ⟨d,q.mono (sdiff_subset_sdiff (subset_biUnion_of_mem J hp) (Subset.refl _)),hq⟩

end VeryFaulty.Weighted
