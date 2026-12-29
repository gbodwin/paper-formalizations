import VeryFaulty.Compression
namespace VeryFaulty.Weighted.Directed
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem trim (G : Arcs V) (w : V × V → ℝ) (P : Arcs V) :
    ∃ H, DPsub G H w P ∧ ∀ e ∈ H, ¬DPsub H (H.erase e) w P := by
  classical
  let A := G.powerset.filter fun H => DPsub G H w P
  have h : G ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    Subset.refl _,fun _ _ _ _ p => p⟩
  obtain ⟨H,hH,hm⟩ := A.exists_min_image Finset.card ⟨_,h⟩
  have dp : DPsub G H w P := (mem_filter.mp hH).2
  refine ⟨H,dp,?_⟩
  intro e he bad
  have sub := bad.1.trans dp.1
  exact (card_erase_lt_of_mem he).not_ge (hm _ (mem_filter.mpr
    ⟨mem_powerset.mpr sub,sub,fun _ _ hp r p => bad.2 hp r (dp.2 hp r p)⟩))

abbrev Color := Fin 24
def classes {A : Type} [Fintype A] {n : ℕ} (u : A ↪ Color × Fin n) (c : Color) :=
  univ.filter fun i => (u i).1 = c

theorem small {A : Type} [Fintype A] {n : ℕ} (u : A ↪ Color × Fin n) (c : Color) :
    (classes u c).card ≤ n := by
  apply le_trans _ (show (univ : Finset (Fin n)).card ≤ n by simp)
  apply card_le_card_of_injOn (fun i => (u i).2)
  · exact fun _ _ => mem_univ _
  exact fun _ hi _ hj eq => u.injective (Prod.ext
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq)

abbrev Triple := Color × Color × Color

theorem slice {n m : ℕ} (G : Arcs V) (w : V × V → ℝ) (hw : ∀ i ∈ G, 0 ≤ w i)
    (P : Fin m → V × V) (hc : n ≤ Fintype.card V)
    (u : V ↪ Color × Fin (n/4)) (v : Fin m ↪ Color × Fin (n/4)) (a : Triple) :
    ∃ B : Arcs V, B.card ≤ DP n ∧ ∀ e ∈ G, (u e.1).1 = a.1 → (u e.2).1 = a.2.1 →
      e ∉ B → DPsub G (G.erase e) w ((classes v a.2.2).image P) := by
  let Q := (classes v a.2.2).image P
  let A := classes u a.1 ∪ classes u a.2.1
  let T := Q.image Prod.fst ∪ Q.image Prod.snd
  have hq : Q.card ≤ n/4 := card_image_le.trans (small _ _)
  have ha : A.card ≤ n/4+n/4 := (card_union_le _ _).trans (Nat.add_le_add (small _ _) (small _ _))
  have ht : T.card ≤ n/4+n/4 := (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans hq) (card_image_le.trans hq))
  have hle : (A ∪ T).card ≤ n := (card_union_le _ _).trans (by omega)
  obtain ⟨S,hs,_,hsn⟩ := exists_subsuperset_card_eq (subset_univ _) hle (by simpa)
  have vis : ∀ e ∈ Q, e.1 ∈ S ∧ e.2 ∈ S := fun _ he =>
    ⟨hs (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ he))),
      hs (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ he)))⟩
  obtain ⟨B,hb,H,dp,hH⟩ := Compression.local_preserver G S w hsn Q (by omega) vis hw
  refine ⟨B,hb,?_⟩
  intro e _ hx hy hn
  have sub : H ⊆ G.erase e := by
    apply subset_erase.mpr
    exact ⟨dp.1,fun he => hn (hH e he
      (hs (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩))))
      (hs (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hy⟩)))))⟩
  refine ⟨erase_subset _ _,?_⟩
  intro x y hp r p
  obtain ⟨a,l,hl⟩ := dp.2 hp r p
  exact ⟨a,l.mono sub,hl⟩

/-- Bounding DP at a constant multiple of the vertex count. Each minimal
preserver edge is critical to some demand, so one triple of color classes
must pay for it. Only direct visible arcs count towards the local budget. -/
theorem scale_DP {m n : ℕ} (hn : 4 ≤ n) (lo : n ≤ m) (hi : m ≤ 2*n+2) :
    DP m ≤ 24^3 * DP n := by
  classical
  obtain ⟨V,inst,de,hv,G,w,P,hw,hardG⟩ := hard m (by omega)
  obtain ⟨H,dp,he⟩ := trim G w (univ.image P)
  have hsize : m ≤ Fintype.card (Color × Fin (n/4)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (hv.le.trans hsize)
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin m).le.trans hsize)
  choose B hb hh using slice H w (fun i h => hw i (dp.1 h)) P (lo.trans hv.ge) u v
  have sub : H ⊆ univ.biUnion B := by
    intro e h
    by_contra bad
    apply he e h
    refine ⟨erase_subset _ _,?_⟩
    intro x y hp r p
    obtain ⟨i,_,hi⟩ := mem_image.mp hp
    let a : Triple := ((u e.1).1,(u e.2).1,(v i).1)
    have notB : e ∉ B a := fun h => bad (mem_biUnion.mpr ⟨a,mem_univ _,h⟩)
    exact (hh a e h rfl rfl notB).2 (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,hi⟩) r p
  have count := card_biUnion_le_card_mul univ B (DP n) (fun i _ => hb i)
  rw [card_univ,show Fintype.card Triple = 24^3 by simp [Triple,Color]] at count
  exact (hardG H dp).trans ((card_le_card sub).trans count)


open Sum

omit [Fintype V] in
theorem inflate {W : Type} [DecidableEq W] (i : V → W) (j : W → V)
    (hji : ∀ x, j (i x) = x)
    (G : Arcs V) (w : V × V → ℝ) (s t : V) (hw : ∀ e ∈ G, 0 ≤ w e)
    (k : ℕ) (hardG : ∀ H, FT Prod.mk G H w {(s,t)} 1 → k ≤ H.card) :
    ∃ (E : Arcs W) (C : W × W → ℝ), (∀ e ∈ E, 0 ≤ C e) ∧
      ∀ H, FT Prod.mk E H C {(i s,i t)} 1 → k ≤ H.card := by
  let f := Prod.map i i
  let g := Prod.map j j
  have left (z) : g (f z) = z := Prod.ext (hji z.1) (hji z.2)
  let E := G.image f
  let C := fun z => w (g z)
  refine ⟨E,C,?_,?_⟩
  · intro e he
    obtain ⟨r,h,rfl⟩ := mem_image.mp he
    simp only [C,left]; exact hw _ h
  intro H ft
  have sub : H.image g ⊆ G := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (ft.1 ha)
    rwa [left]
  refine (hardG (H.image g) ?_).trans card_image_le
  refine ⟨sub,?_⟩
  intro F hf hc x y hxy r
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp hxy)
  refine ⟨fun ⟨a,p,ha⟩ => ⟨a,p.mono (sdiff_subset_sdiff sub (Subset.refl _)),ha⟩,?_⟩
  rintro ⟨a,p,ha⟩
  have up {u v d} (q : Path (G \ F) w u v d) : Path (E \ F.image f) C (i u) (i v) d := by
    induction q with
    | nil => exact .nil
    | @step x y d _ he ih =>
      have h : (i x,i y) ∈ E \ F.image f := by
        refine mem_sdiff.mpr ⟨mem_image_of_mem f (mem_sdiff.mp he).1,?_⟩
        intro bad
        obtain ⟨z,hz,heq⟩ := mem_image.mp bad
        have heq' : z = (x,y) := Function.LeftInverse.injective left heq
        exact (mem_sdiff.mp he).2 (heq' ▸ hz)
      have eq : C (i x,i y) = w (x,y) := by simp [C,g,hji]
      rw [← eq]
      exact ih.step h
  have down {u v d} (q : Path (H \ F.image f) C u v d) :
      Path (H.image g \ F) w (j u) (j v) d := by
    induction q with
    | nil => exact .nil
    | @step u v d _ he ih =>
      have h : g (u,v) ∈ H.image g \ F := by
        obtain ⟨h,hn⟩ := mem_sdiff.mp he
        refine mem_sdiff.mpr ⟨mem_image_of_mem g h,?_⟩
        intro hz
        obtain ⟨b,_,hb⟩ := mem_image.mp (ft.1 h)
        change f b = (u,v) at hb
        rw [← hb,left] at hz
        exact hn (mem_image.mpr ⟨b,hz,hb⟩)
      exact ih.step h
  obtain ⟨d,q,hd⟩ := (ft.2 (image_mono f hf) (card_image_le.trans hc) (mem_singleton_self _) r).mpr
    ⟨_,up p,ha⟩
  exact ⟨_,by simpa only [hji] using down q,hd⟩

/-- Lemma 4.6 at the actual vertex count, with a uniform constant. -/
theorem directed_lower (N : ℕ) (hn : 9 ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = N ∧
    ∃ (G : Arcs V) (w : V × V → ℝ) (s t : V), (∀ i ∈ G, 0 ≤ w i) ∧ s ≠ t ∧
      ∀ H, FT Prod.mk G H w {(s,t)} 1 → DP N ≤ 24^3*H.card := by
  let n := (N-1)/2
  have h : 4 ≤ n := by unfold n; omega
  have cmp := scale_DP (m := N) h (by unfold n; omega) (by unfold n; omega)
  obtain ⟨V,inst,de,hv,G,w,s,t,hw,hst,hg⟩ := lemma46 n (by omega)
  let W := V ⊕ Fin (N-(2*n+1))
  obtain ⟨E,C,hC,hH⟩ := inflate (W := W) inl (Sum.elim id (fun _ => s)) (fun _ => rfl)
    G w s t hw _ hg
  refine ⟨W,inferInstance,inferInstance,?_,E,C,inl s,inl t,hC,fun he => hst (inl.inj he),
    fun H hft => cmp.trans (Nat.mul_le_mul_left _ (hH H hft))⟩
  unfold W
  rw [Fintype.card_sum,Fintype.card_fin,hv]
  unfold n; omega

end VeryFaulty.Weighted.Directed
