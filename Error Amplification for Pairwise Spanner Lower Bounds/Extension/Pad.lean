import Amplification
open SimpleGraph Finset Amplification
open scoped Classical
namespace Extension
noncomputable section
variable {V W : Type} {N X b : ℕ}

def count (sub : Bool) (P : Finset (V × V)) :=
  if sub then (terminals P).card else P.card

def feasible (sub : Bool) (N X : ℕ) : Prop :=
  if sub then 2 ≤ X ∧ X ≤ N else 1 ≤ X ∧ X ≤ N^2

def shape (sub : Bool) (P : Finset (V × V)) (X : ℕ) : Prop :=
  if sub then ∃ S : Finset V, S.card = X ∧ P = S ×ˢ S else P.card = X

def Target (sub : Bool) (N X b : ℕ) (cost L : ℝ) : Prop :=
  ∃ (G : SimpleGraph (Fin N)) (P : Finset (Fin N × Fin N)), shape sub P X ∧
    ∀ H, Spans G H P b → cost ≤ L*H.edgeFinset.card

def liftP (f : V ↪ W) (P : Finset (V × V)) := P.image fun p => (f p.1,f p.2)
lemma mapped (f : V ↪ W) {P : Finset (V × V)} {x y : V} (h : (x,y) ∈ P) :
    (f x,f y) ∈ liftP f P := mem_image.mpr ⟨(x,y),h,rfl⟩
lemma lift_count (sub : Bool) (f : V ↪ W) (P : Finset (V × V)) :
    count sub (liftP f P) = count sub P := by
  unfold count
  split
  · have e : terminals (liftP f P) = (terminals P).image f := by
      simp only [terminals,liftP,image_union,image_image,Function.comp_def]
    rw [e,card_image_of_injective _ f.injective]
  · exact card_image_of_injective _ (fun _ _ eq => Prod.ext
      (f.injective (congrArg Prod.fst eq)) (f.injective (congrArg Prod.snd eq)))

lemma enlarge [Fintype V] {sub : Bool} {P : Finset (V × V)}
    (space : feasible sub (Fintype.card V) X) (h : count sub P ≤ X) :
    ∃ Q, P ⊆ Q ∧ shape sub Q X := by
  cases sub
  · obtain ⟨Q,hQ,_,h'⟩ := exists_subsuperset_card_eq (subset_univ P) h
      (by simpa [sq] using (show X ≤ (Fintype.card V)^2 from (show 1 ≤ X ∧ _ from space).2))
    exact ⟨Q,hQ,h'⟩
  · obtain ⟨S,hS,_,h'⟩ := exists_subsuperset_card_eq (subset_univ (terminals P)) h
      (by rw [card_univ]; exact (show 2 ≤ X ∧ X ≤ Fintype.card V from space).2)
    refine ⟨S ×ˢ S,?_,?_⟩
    · intro p hp
      exact mem_product.mpr ⟨hS (mem_union_left _ (mem_image_of_mem Prod.fst hp)),
        hS (mem_union_right _ (mem_image_of_mem Prod.snd hp))⟩
    · simp only [shape,ite_true]; exact ⟨S,h',rfl⟩

theorem pad [Fintype V] {sub : Bool} {P : Finset (V × V)}
    (G : SimpleGraph V) {cost L : ℝ} (hL : 0 ≤ L)
    (space : feasible sub N X) (hn : Fintype.card V ≤ N) (hx : count sub P ≤ X)
    (hard : ∀ H, Spans G H P b → cost ≤ L*H.edgeFinset.card) :
    Target sub N X b cost L := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin N) by simpa)
  obtain ⟨Q,hq,hQ⟩ := enlarge (sub := sub) (P := liftP f P)
    (by rw [Fintype.card_fin]; exact space) ((lift_count sub f P).trans_le hx)
  refine ⟨G.map f,Q,hQ,?_⟩
  intro H h
  have hs : Spans G (SimpleGraph.comap f H) P b := by
    refine ⟨fun _ _ e => map_adj_apply.mp (h.1 e),?_⟩
    rintro ⟨x,y⟩ hp
    apply (Threshold.reflect h.1 x y).trans
    rw [← Threshold.preserve G f]
    exact h.2 _ (hq (mapped f hp))
  have hsub := card_le_card (edgeFinset_mono (map_comap_le f H))
  rw [Threshold.map_count] at hsub
  exact (hard _ hs).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsub) hL)
end
end Extension
