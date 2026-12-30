import Hierarchy.Stretch
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {V : Type} {G S : Graph V} {x y z : V} {n m : ℕ}

theorem line (w : Walk G.adj x y n) :
    ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ ∀ i, i < n → G.adj (f i) (f (i+1)) := by
  induction w with
  | nil x => exact ⟨fun _ => x,rfl,rfl,by intros; omega⟩
  | @step a b e =>
    refine ⟨fun i => if i = 0 then a else b,rfl,rfl,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i; exact e
  | @join x y z i j _ _ ih jh =>
    obtain ⟨f,hx,hy,p⟩ := ih
    obtain ⟨g,hy',hz,q⟩ := jh
    refine ⟨fun t => if t < i then f t else g (t-i),?_,?_,?_⟩
    · by_cases h : 0 < i
      · simp [h,hx]
      · have he : i = 0 := by omega
        subst i; simp [hy',← hy,hx]
    · simp [hz]
    · intro t ht
      by_cases h : t < i
      · by_cases he : t+1 < i
        · simpa [h,he] using p t h
        · have e : t+1=i := by omega
          have := p t h
          rw [e,hy] at this
          simp [h,e,hy',this]
      · simpa [h,show ¬t+1 < i by omega,show t+1-i=t-i+1 by omega] using
          q (t-i) (by omega)

theorem piece (f : ℕ → V) (h : ∀ i, i < n → G.adj (f i) (f (i+1))) {i j : ℕ}
    (lo : i ≤ j) (hi : j ≤ n) : Walk G.adj (f i) (f j) (j-i) := by
  have w : Walk G.adj (f (i+0)) (f (i+(j-i))) (j-i) :=
    walk_line (fun k => f (i+k)) (fun k hk => h (i+k) (by omega))
  simpa [Nat.add_sub_of_le lo] using w

abbrev Edges (V : Type) := Finset (V × V)

def subgraph (G : Graph V) (E : Edges V) : Graph V where
  adj x y := G.adj x y ∧ arc E x y
  symm := fun ⟨h,g⟩ => ⟨G.symm h,g.symm⟩
  noLoop := fun _ h => G.noLoop _ h.1

theorem mono {E D : Edges V} (h : E ⊆ D) :
    ∀ x y, (subgraph G E).adj x y → (subgraph G D).adj x y := by
  rintro x y ⟨g,e|e⟩
  · exact ⟨g,Or.inl (h e)⟩
  · exact ⟨g,Or.inr (h e)⟩

theorem AdjNear (h : G.adj x y) : Near G x y 1 := ⟨_,.step h,le_rfl⟩

theorem path_set (w : Walk G.adj x y n) :
    ∃ E : Edges V, E.card ≤ n ∧ Near (subgraph G E) x y n := by
  induction w with
  | nil => exact ⟨∅,by simp,.refl _ _⟩
  | @step x y h =>
    exact ⟨{(x,y)},by simp,AdjNear ⟨h,Or.inl (by simp)⟩⟩
  | join _ _ ih jh =>
    obtain ⟨A,ha,l⟩ := ih
    obtain ⟨B,hb,r⟩ := jh
    exact ⟨A ∪ B,(Finset.card_union_le _ _).trans (Nat.add_le_add ha hb),
      (l.lift (mono Finset.subset_union_left)).trans (r.lift (mono Finset.subset_union_right))⟩

theorem Near.min (h : Near G x y n) : ∃ m ≤ n, Shortest G x y m := by
  obtain ⟨i,w,l⟩ := h
  have e : ∃ i, Walk G.adj x y i := ⟨i,w⟩
  exact ⟨Nat.find e,(Nat.find_min' e w).trans l,Nat.find_spec e,fun _ g => Nat.find_min' e g⟩

theorem shortest_le (h : Shortest G x y n) (p : Near G x y m) : n ≤ m := by
  obtain ⟨_,w,l⟩ := p
  exact (h.2 _ w).trans l

end
end Hierarchy.Upper
