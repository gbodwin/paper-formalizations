import Toll
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Finset
open scoped Classical
noncomputable section
namespace Lanes
variable {T W : ℕ}

/-- A relaxation of the level-zero graph. Every edge incident to a sample is free.
So is every edge with an endpoint having no sample within one step. -/
def free {X : Type} (F : Graph X) (C : Finset X) (x y : X) :=
  x ∈ C ∨ y ∈ C ∨ ¬ Access F C 1 x ∨ ¬ Access F C 1 y

def Serves {X : Type} (margin : ℕ) (F : Graph X) (C B : Finset X) (E : Edges X) :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ n, Shortest F x y n → ¬ Access F B (n+margin) x →
    ∃ k, Walk (fun a b => F.adj a b ∧ (free F C a b ∨ arc E a b)) x y k ∧ k ≤ n+2

def Ready (C : Finset (V T W)) :=
  (∀ c : Core T, Sum.inl c ∉ C) ∧ ∀ z : Label T, ∃ w, leaf z w ∈ C

def Good (C B : Finset (V T W)) (s : S T) :=
  Ready C ∧ ∀ x ∈ localSet s W, x ∉ B

theorem clustered {C : Finset (V T W)} (hc : Ready C) (s : S T) (j : J T)
    (t : ℕ) (ht : t ≤ L T) : Access (G T W) C 1 (node s j t) := by
  by_cases h : t ≤ P T
  · let f : Fin (P T+1) := ⟨t,by omega⟩
    obtain ⟨w,hw⟩ := hc.2 (hub s.1 (.inl f))
    exact ⟨_,hw,AdjNear (Or.inl (.early s j f w))⟩
  · unfold L at ht
    let f : Fin T := ⟨t-P T-1,by omega⟩
    obtain ⟨w,hw⟩ := hc.2 (hub s.1 (.inr (j.1,f)))
    have e : t = P T+f.val+1 := by dsimp [f];omega
    rw [e]
    exact ⟨_,hw,AdjNear (Or.inl (.late s j f w))⟩

theorem toll {margin : ℕ} (hm : margin ≤ 1) {C B : Finset (V T W)} {E : Edges (V T W)} (sub : B ⊆ C)
    (cover : Serves margin (G T W) C B E) (s : S T) (good : Good C B s)
    (j : J T) (u : A T) (v : Fin T) :
    (∃ b, paid E s (j.1,b) u.val) ∨ paid E s j (P T+v.val) := by
  by_contra! fail
  obtain ⟨w,hw⟩ := good.1.2 (left s)
  obtain ⟨z,hz⟩ := good.1.2 (right s.2 j)
  obtain ⟨l,hl,path⟩ := (route s j w z).min
  have far := strict s w (B := B) (fun x h => good.1.1 x (sub h)) good.2
  obtain ⟨n,p,hn⟩ := cover _ hw _ hz l path (fun a => far (a.more (by omega)))
  have cost {x y : V T W} (h : free (G T W) C x y ∨ arc E x y) :
      ∀ r k t, t < L T → x = node r k t → y = node r k (t+1) → paid E r k t := by
    rintro r k t ht rfl rfl
    rcases h with (a|a|a|a)|a
    · exact (good.1.1 _ a).elim
    · exact (good.1.1 _ a).elim
    · exact (a (clustered good.1 _ _ _ ht.le)).elim
    · exact (a (clustered good.1 _ _ _ ht)).elim
    · exact a
  have low := p.lower (price s j u v) (by
    intro x y h
    rcases h with ⟨e|e,h⟩
    · exact (price_link E s j u v fail.1 fail.2 e (cost h)).1
    have flip : free (G T W) C y x ∨ arc E y x := by
      rcases h with (a|a|a|a)|a
      · exact .inl (.inr (.inl a))
      · exact .inl (.inl a)
      · exact .inl (.inr (.inr (.inr a)))
      · exact .inl (.inr (.inr (.inl a)))
      · exact .inr a.symm
    exact (price_link E s j u v fail.1 fail.2 e (cost flip)).2)
  simp [price,paint,leaf,left,right] at low
  omega

abbrev Key (T : ℕ) := S T × A T × A T
def number (j : J T) (t : ℕ) : ℕ :=
  if t < P T then t else T*j.2.val+(t-P T)

def tag : V T W × V T W → Option (S T × A T × ℕ)
  | (.inl ((s,j),t),.inl (_,r)) => some (s,j.1,number j (min t.val r.val))
  | _ => none

theorem register {E : Edges (V T W)} {s : S T} {j : J T} {t : ℕ}
    (ht : t < L T) (h : paid E s j t) :
    some (s,j.1,number j t) ∈ E.image tag := by
  rcases h with h|h
  · exact mem_image.mpr ⟨_,h,by simp [tag,node,min_eq_left ht.le,min_eq_left (show t+1 ≤ L T from ht)]⟩
  · exact mem_image.mpr ⟨_,h,by simp [tag,node,min_eq_left ht.le,min_eq_left (show t+1 ≤ L T from ht)]⟩

theorem count {margin : ℕ} (hm : margin ≤ 1) {C B : Finset (V T W)} {E : Edges (V T W)} (sub : B ⊆ C)
    (cover : Serves margin (G T W) C B E) :
    (univ.filter (Good C B)).card * (P T * P T) ≤ E.card := by
  let f : Key T → Option (S T × A T × ℕ) := fun x => some (x.1,x.2.1,x.2.2.val)
  have inj : Function.Injective f := by
    rintro ⟨s,a,u⟩ ⟨s',a',u'⟩ e
    simpa [f,Fin.ext_iff] using e
  let keys := (univ.filter (Good C B)) ×ˢ (univ : Finset (A T × A T))
  have subtag : keys.image f ⊆ E.image tag := by
    intro y h
    obtain ⟨⟨s,a,u⟩,hk,rfl⟩ := mem_image.mp h
    have hg := (mem_filter.mp (mem_product.mp hk).1).2
    obtain ⟨⟨b,v⟩,e⟩ := (finProdFinEquiv (m := T) (n := T)).surjective u
    rcases toll hm sub cover s hg (a,b) u v with ⟨b',p⟩|p
    · have r := register (Nat.lt_of_lt_of_le (show u.val < P T from u.isLt)
        (Nat.le_add_right _ T) : u.val < L T) p
      have n : number (a,b') u.val = u.val := ite_eq_left u.isLt
      rw [n] at r
      exact r
    have eq := congrArg Fin.val e
    simp [finProdFinEquiv] at eq
    have n : number (a,b) (P T+v.val) = u.val := by
      simp [number]
      omega
    have r := register (show P T+v.val < L T from Nat.add_lt_add_left v.isLt _) p
    rw [n] at r
    exact r
  have h := (card_le_card subtag).trans card_image_le
  rw [card_image_of_injective _ inj] at h
  unfold keys at h
  rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin] at h
  exact h
end Lanes
end
