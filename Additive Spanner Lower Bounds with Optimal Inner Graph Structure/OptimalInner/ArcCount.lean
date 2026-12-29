import OptimalInner.Family

/-! Exact counting for the pruned graph. A label and an edge index can
be recovered from an oriented arc and the missing direction's local code. -/
namespace OptimalInner.Outer

variable {r a : ℤ} {A B : Finset ℤ} {D : Finset (ℤ × ℤ)}

def endpointsOf (e : Arc) : Finset Vertex := {e.1,advance e.1 e.2}
noncomputable def undirected (a r : ℤ) (D : Finset (ℤ × ℤ)) :=
  (arcs a r D).image endpointsOf

theorem z_inc {p : Vertex} {w : ℤ} (hr : 0 < r) (hw : allowed r w) :
    p.z < (advance p w).z := by
  have hp : 0 < w := by linarith [hw.1]
  unfold advance
  split <;> dsimp <;> linarith [sq_pos_of_pos hp]

theorem count_undirected (hr : 0 < r) (ha : 8*r ≤ a) (hd : Valid r D) :
    (undirected a r D).card = (arcs a r D).card := by
  apply Finset.card_image_iff.mpr
  rintro ⟨p,w⟩ hp ⟨q,v⟩ hq eq
  have h := congrArg (fun s : Finset Vertex => (s : Set Vertex)) eq
  simp only [endpointsOf, Finset.coe_insert, Finset.coe_singleton] at h
  rcases Set.pair_eq_pair_iff.mp h with ⟨rfl,h⟩ | ⟨h,h'⟩
  · unfold advance at h
    split at h <;> simp at h <;> simp [h]
  · have h₁ := z_inc (p := p) hr (arc_info hr ha hd hp).2.2
    have h₂ := z_inc (p := q) hr (arc_info hr ha hd hq).2.2
    change p.z < (advance p w).z at h₁
    change q.z < (advance q v).z at h₂
    rw [h'] at h₁
    rw [← h] at h₂
    exact False.elim (lt_asymm h₁ h₂)

def Alphabet (A : Finset ℤ) (D : Finset (ℤ × ℤ)) :=
  ∀ z ∈ D, z.1 ∈ A ∧ z.2 ∈ A

theorem upper (hr : 0 < r) (ha : 8*r ≤ a) (hd : Valid r D)
    (alphabet : Alphabet A D) :
    (arcs a r D).card ≤ (vertices a r).card * A.card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card
  intro e he
  refine Finset.mem_product.mpr ⟨(arc_info hr ha hd he).1,?_⟩
  obtain ⟨d,h,i,-,rfl⟩ := arc_iff.mp he
  obtain ⟨h₁,h₂⟩ := alphabet _ (family_iff.mp h).1.2
  change coord _ _ _ ∈ A
  unfold coord
  split <;> assumption

structure Code (D : Finset (ℤ × ℤ)) (B : Finset ℤ) where
  tag : Bool → ℤ × ℤ → ℤ
  bound : ∀ b z, z ∈ D → tag b z ∈ B
  separate : ∀ b z z', z ∈ D → z' ∈ D →
    coord z.1 z.2 b = coord z'.1 z'.2 b → tag b z = tag b z' → z = z'

def encode (code : Code D B) (s : Label × ℕ) : Arc × ℤ :=
  (arc s.1 s.2,code.tag (atV s.1 s.2).side s.1.2)

theorem decode (hr : 0 < r) (ha : 8*r ≤ a) (hd : Valid r D) (code : Code D B)
    {d d' : Label} {i j : ℕ} (h : d ∈ family a r D) (h' : d' ∈ family a r D)
    (eq : encode code (d,i) = encode code (d',j)) : d = d' ∧ i = j := by
  obtain ⟨⟨hp,hz⟩,-⟩ := family_iff.mp h
  obtain ⟨⟨hp',hz'⟩,-⟩ := family_iff.mp h'
  rcases d with ⟨p,z⟩
  rcases d' with ⟨q,z'⟩
  simp only [encode,arc,atV,Prod.mk.injEq] at eq
  obtain ⟨⟨e,e'⟩,et⟩ := eq
  rw [e] at et e'
  have ez := code.separate _ z z' hz hz' e' et
  subst z'
  obtain ⟨hx,hy⟩ := hd z hz
  obtain ⟨rfl,rfl⟩ := recover hr hx hy (start_info hr ha hp).1 (start_info hr ha hp').1 e
  exact ⟨rfl,rfl⟩

theorem lower (hr : 0 < r) (ha : 8*r ≤ a) (hd : Valid r D) (code : Code D B) :
    (family a r D).card * (a/(4*r)).toNat ≤ (arcs a r D).card * B.card := by
  let n := (a/(4*r)).toNat
  suffices ((family a r D) ×ˢ Finset.range n).card ≤ ((arcs a r D) ×ˢ B).card by
    simpa [Finset.card_product,n] using this
  apply Finset.card_le_card_of_injOn (encode code)
  · rintro ⟨d,i⟩ h
    obtain ⟨hd',hi⟩ := Finset.mem_product.mp h
    have hstep := (family_iff.mp hd').2
    have hin : i < n := Finset.mem_range.mp hi
    have hq := Int.ediv_mul_le a (show 4*r ≠ 0 by omega)
    have hdiv : a/(4*r) ≤ (steps a r d : ℤ) := by
      apply le_of_mul_le_mul_right _ (show 0 < 4*r by omega)
      linarith
    have his : i < steps a r d := by unfold n at hin; omega
    exact Finset.mem_product.mpr ⟨arc_iff.mpr ⟨d,hd',i,his,rfl⟩,
      code.bound _ _ (family_iff.mp hd').1.2⟩
  · rintro ⟨d,i⟩ h ⟨d',j⟩ h' he
    obtain ⟨e,f⟩ := decode hr ha hd code (Finset.mem_product.mp h).1
      (Finset.mem_product.mp h').1 he
    exact Prod.ext e f

def productCode (A : Finset ℤ) : Code (A ×ˢ A) A where
  tag b z := coord z.1 z.2 (!b)
  bound b z hz := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    cases b
    · exact h₂
    · exact h₁
  separate b z z' _ _ e f := by
    cases b
    · exact Prod.ext e f
    · exact Prod.ext f e

theorem unstriped (hr : 0 < r) (ha : 8*r ≤ a) (hA : ∀ w ∈ A, allowed r w) :
    (family a r (A ×ˢ A)).card * (a/(4*r)).toNat ≤
      (undirected a r (A ×ˢ A)).card * A.card ∧
    (undirected a r (A ×ˢ A)).card ≤ (vertices a r).card * A.card := by
  have hd : Valid r (A ×ˢ A) := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    exact ⟨hA _ h₁,hA _ h₂⟩
  rw [count_undirected hr ha hd]
  exact ⟨lower hr ha hd (productCode A), upper hr ha hd (fun _ h => Finset.mem_product.mp h)⟩

end OptimalInner.Outer
