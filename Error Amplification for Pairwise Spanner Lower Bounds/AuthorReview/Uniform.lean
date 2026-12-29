import AuthorReview.Bridge
open SimpleGraph Finset Amplification
open scoped Classical
namespace AuthorReview
noncomputable section
variable {V W : Type} {G : SimpleGraph V} {R : SimpleGraph W}
    {H : SimpleGraph (V ⊕ W)} {P : Finset (V × V)}

def liftPairs (f : V ↪ W) (P : Finset (V × V)) :=
  P.image (fun p => (f p.1,f p.2))

lemma mapped (f : V ↪ W) {x y : V} (h : (x,y) ∈ P) : (f x,f y) ∈ liftPairs f P :=
  mem_image.mpr ⟨(x,y),h,rfl⟩

lemma lifted (f : V ↪ W) (P : Finset (V × V)) :
    (liftPairs f P).card = P.card ∧ (terminals (liftPairs f P)).card = (terminals P).card := by
  constructor
  · exact card_image_of_injective _ (fun _ _ eq => Prod.ext
      (f.injective (congrArg Prod.fst eq)) (f.injective (congrArg Prod.snd eq)))
  have e : terminals (liftPairs f P) = (terminals P).image f := by
    simp only [terminals,liftPairs,image_union,image_image,Function.comp_def]
  rw [e,card_image_of_injective _ f.injective]

lemma pull (sub : H ≤ augment G R) {x y : V} {a b : V ⊕ W} (p : H.Walk a b)
    (hx : a = .inl x) (hy : b = .inl y) :
    ∃ q : (SimpleGraph.comap (left V W) H).Walk x y, q.length = p.length := by
  induction p generalizing x with
  | nil =>
    have e := Sum.inl.inj (hx.symm.trans hy)
    subst x
    exact ⟨.nil,rfl⟩
  | @cons a c z e p ih =>
    subst a
    obtain ⟨u,hu,_⟩ := separate _ _ (sub e)
    obtain ⟨q,hq⟩ := ih hu hy
    have ha : (SimpleGraph.comap (left V W) H).Adj x u := by
      change H.Adj (.inl x) (.inl u)
      rw [← hu]
      exact e
    exact ⟨.cons ha q,by rw [Walk.length_cons,hq,Walk.length_cons]⟩

lemma restrict {b : ℕ} (h : Spans (augment G R) H (liftPairs (left V W) P) b) :
    Spans G (SimpleGraph.comap (left V W) H) P b := by
  constructor
  · intro x y e
    obtain ⟨z,hz,he⟩ := separate G R (h.1 e)
    exact (Sum.inl.inj hz).symm ▸ he
  rintro ⟨x,y⟩ hp
  let f := left V W
  have e : (SimpleGraph.comap f H).edist x y ≤ H.edist (f x) (f y) := by
    by_cases hr : H.Reachable (f x) (f y)
    · obtain ⟨p,he⟩ := hr.exists_walk_length_eq_edist
      obtain ⟨q,hq⟩ := pull h.1 p (x := x) (y := y) rfl rfl
      exact (edist_le q).trans_eq (by rw [hq,he])
    · rw [edist_eq_top_of_not_reachable hr]; exact le_top
  have e' := h.2 (f x,f y) (mapped f hp)
  have lo : G.map f ≤ augment G R := le_sup_left
  exact e.trans (e'.trans (add_le_add_left
    ((edist_anti lo).trans_eq (Threshold.preserve G f x y)) _))

lemma restrict_count [Fintype V] [Fintype W] :
    (SimpleGraph.comap (left V W) H).edgeFinset.card ≤ H.edgeFinset.card := by
  have h := card_le_card (edgeFinset_mono (map_comap_le (left V W) H))
  rw [Threshold.map_count] at h
  exact h

/-- The raw edge, order, demand and terminal comparisons have k-only constants.
Only the forced fraction depends on the input hardness ratio C. -/
theorem uniform_main [Fintype V] (G : SimpleGraph V) (P : Finset (V × V))
    {k : ℕ} (hk : 0 < k) (C : ℝ) (hc : 0 < C)
    (hard : ∀ M, Spans G M P 0 → (G.edgeFinset.card : ℝ) ≤ C*M.edgeFinset.card) :
    let t := (terminals P).card
    let u := t^(k-1)
    let n := Fintype.card V
    let e := G.edgeFinset.card
    ∃ (Z : Type) (_inst : Fintype Z) (J : SimpleGraph Z) (Q : Finset (Z × Z)),
      n*u ≤ Fintype.card Z ∧ Fintype.card Z ≤ (10*(k+k*k)*10^k+1)*(n*u) ∧
      P.card*u ≤ Q.card ∧ Q.card ≤ 7*(P.card*u) ∧
      t^k ≤ (terminals Q).card ∧ (terminals Q).card ≤ 2*10^k*t^k ∧
      e*u ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ (36*(k+k*k)*10^k+1)*(e*u) ∧
      ∀ H, Spans J H Q (2*k-1) →
        (e : ℝ)*u ≤ C*((2*32^k : ℕ) : ℝ)*H.edgeFinset.card := by
  intro t u n e
  obtain ⟨M,hm,_,Y,inst,F,B,h⟩ := amplification G P hk
  obtain ⟨R,hr⟩ := filler G u
  let X := Fin (n*u)
  let f := left Y X
  refine ⟨Y ⊕ X,inferInstance,augment F R,liftPairs f B,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin]; exact Nat.le_add_left .. 
  · rw [Fintype.card_sum,Fintype.card_fin,add_mul,one_mul]
    exact Nat.add_le_add_right h.vertices' _
  · rw [(lifted f B).1]; exact h.pairs
  · rw [(lifted f B).1]; exact h.pairs'
  · rw [(lifted f B).2]; exact h.endpoints
  · rw [(lifted f B).2]; exact h.endpoints'
  · rw [augment_card,hr]; exact Nat.le_add_left ..
  · rw [augment_card,hr,add_mul,one_mul]
    exact Nat.add_le_add_right (h.edges.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (card_le_card (edgeFinset_mono hm.1))))) _
  intro H hs
  have lower : M.edgeFinset.card*u ≤ 2*32^k*H.edgeFinset.card :=
    (h.hard _ (restrict hs)).trans (Nat.mul_le_mul_left _ restrict_count)
  apply (mul_le_mul_of_nonneg_right (hard M hm) (Nat.cast_nonneg u)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast lower) hc.le
end
end AuthorReview
