import Ledger.Good
namespace VeryFaulty.Unit.Identify
open Finset
variable {A B I J V : Type} [DecidableEq V] [DecidableEq A] [DecidableEq B]
  {X : I → V} {Y : J → V} {u : I → A} {v : J → B} (D : Layout X Y u v)
  {K : Edges V} {P F : Edges A} {Q R : Edges B}

def damage (F : Edges A) (R : Edges B) := lift D.left F ∪ lift D.right R

theorem remove (f : A ↪ V) (e : V × V) :
    e ∈ lift f (P \ F) ↔ e ∈ lift f P ∧ e ∉ lift f F := by
  simp only [lift,mem_image,mem_sdiff]
  constructor
  · rintro ⟨a,⟨hp,hn⟩,rfl⟩
    refine ⟨⟨a,hp,rfl⟩,?_⟩
    rintro ⟨b,hb,eq⟩
    exact hn (map_inj f.injective eq ▸ hb)
  · rintro ⟨⟨a,hp,rfl⟩,hn⟩
    exact ⟨a,⟨hp,fun h => hn ⟨a,h,rfl⟩⟩,rfl⟩

omit [DecidableEq A] [DecidableEq B] in
theorem separate (e : V × V) (l : e ∈ lift D.left P) (r : e ∈ lift D.right Q) : False := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp l
  obtain ⟨y,_,eq⟩ := mem_image.mp r
  exact D.apart x.1 y.1 (Prod.mk.inj eq).1.symm

theorem erase_outer (free : ∀ e ∈ K, e ∉ damage D F R) :
    unionGraph D P K Q \ damage D F R = unionGraph D (P \ F) K (Q \ R) := by
  ext e
  have h := free e
  simp only [mem_sdiff,damage,unionGraph,mem_union,remove] at h ⊢
  have hl := separate D (P := P) (Q := R) e
  have hr := separate D (P := F) (Q := Q) e
  tauto

variable {L g k β : ℕ} {d e : ℕ} {z : I → Fin d} {w : J → Fin e}
  (M : Layout X Y (fun i => leaf (z i)) (fun j => leaf (w j)))

theorem outside (hon : On K M.Z) (i : I) (j : J) :
    ∀ a ∈ K, a ∉ damage M (cut (z i)) (cut (w j)) := by
  intro a ha h
  rcases mem_union.mp h with h|h
  · obtain ⟨⟨x,y⟩,hc,rfl⟩ := mem_image.mp h
    obtain ⟨b,rfl⟩ := M.meetL x (hon ha).1
    obtain ⟨c,rfl⟩ := M.meetL y (hon ha).2
    have := (cut_spec _).1 hc
    rw [tree,Comb.mem] at this
    exact notMem_empty _ this.2
  · obtain ⟨⟨x,y⟩,hc,rfl⟩ := mem_image.mp h
    obtain ⟨b,rfl⟩ := M.meetR x (hon ha).1
    obtain ⟨c,rfl⟩ := M.meetR y (hon ha).2
    have := (cut_spec _).1 hc
    rw [tree,Comb.mem] at this
    exact notMem_empty _ this.2

/-- Finite identified-leaf implication for any admissible terminal counts.
One can use every leaf when g = 1. -/
theorem transfer (hd : 0 < d) (he : 0 < e)
    (hz : Spaced z g) (hw : Spaced w g) (hon : On K M.Z)
    (inner : Inner K X Y L g k) (small : β < g) (H : Edges V)
    (pres : FT (unionGraph M (tree d) K (tree e)) H one
      {(M.left (root hd),M.right (root he))} 2 β) : k ≤ (H ∩ K).card := by
  by_contra! bad
  let U := H ∩ K
  have sub : U ⊆ K := inter_subset_right
  obtain ⟨i,j,p,far⟩ := inner.2.2 U sub bad
  let F := cut (z i)
  let R := cut (w j)
  have l := lemmaB7 hd z hz i
  have r := lemmaB7 he w hw j
  have legal : damage M F R ⊆ unionGraph M (tree d) K (tree e) := by
    intro a h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_union_left _ (image_mono _ (cut_spec _).1 h))
    · exact mem_union_right _ (image_mono _ (cut_spec _).1 h)
  have budget : (damage M F R).card ≤ 2 := (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (cut_spec _).2) (card_image_le.trans (cut_spec _).2))
  have free := outside M hon i j
  have full : Walk (unionGraph M (tree d) K (tree e) \ damage M F R) one
      (M.left (root hd)) (M.right (root he)) (radius (z i)+L+radius (w j)) := by
    rw [erase_outer M free]
    exact short M l.route r.route p
  obtain ⟨a,q,hq⟩ := pres.2 legal budget (mem_singleton_self _) ⟨_,full,le_rfl⟩
  have project : H ⊆ unionGraph M (tree d) U (tree e) := by
    intro a ha
    have h := pres.1 ha
    simp only [U,unionGraph,mem_union,mem_inter] at h ⊢
    tauto
  have path := q.mono (sdiff_subset_sdiff project (Subset.refl _))
  rw [erase_outer M (fun a ha => free a (sub ha))] at path
  have := shield M (fun _ _ h => hon (sub h)) (inner.restrictSep sub) l r far a path
  omega

theorem exact (hd : 0 < d) (he : 0 < e) (hz : Function.Injective z)
    (hw : Function.Injective w) (hon : On K M.Z) (forced : Forced K X Y L) (H : Edges V)
    (pres : FT (unionGraph M (tree d) K (tree e)) H one
      {(M.left (root hd),M.right (root he))} 2 0) : K ⊆ H := by
  have sep {A : Type} {n : ℕ} (f : A → Fin n) (h : Function.Injective f) : Spaced f 1 := by
    intro i j hij
    have : f i ≠ f j := fun a => hij (h a)
    unfold radius Comb.gap; omega
  have bound := transfer M hd he (sep z hz) (sep w hw) hon forced.inner (by decide) H pres
  have eq := eq_of_subset_of_card_le (show H ∩ K ⊆ K from inter_subset_right) bound
  exact fun a ha => (mem_inter.mp (eq.symm ▸ ha : a ∈ H ∩ K)).1

end VeryFaulty.Unit.Identify
