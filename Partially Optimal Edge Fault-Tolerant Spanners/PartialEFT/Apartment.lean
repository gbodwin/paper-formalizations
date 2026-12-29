import PartialEFT.Orbit

namespace PartialEFT.Suzuki
open MulAction

/-- The two types of vertices on an alternating path. -/
def oddSide (i : ℕ) : Bool := decide (i % 2 = 1)
theorem otherSide (i : ℕ) : oddSide (i+1) = !oddSide i := by
  apply Bool.eq_iff_iff.mpr
  simp [oddSide]
  omega

/-- Right products of elements fixing one of the base vertices. -/
inductive ProductOf {G X : Type} [Group G] [MulAction G X] (o : Bool → X) : G → Prop
  | one : ProductOf o 1
  | append {a b : G} (i : Bool) : ProductOf o a → b • o i = o i → ProductOf o (a*b)

variable {G X : Type} [Group G] [MulAction G X]

/-- Rank-one factorization, together with a path of eight flags.
P need only preserve the two height functions. -/
structure Apartment (G X : Type) [Group G] [MulAction G X] where
  o : Bool → X
  s : Bool → G
  U : Bool → Set G
  P : Subgroup G
  h : Bool → X → ℕ
  v : ℕ → X
  w : ℕ → G
  gen : ∀ g : G, ProductOf o g
  split : ∀ b (g : G), g • o b = o b → g • o (!b) = o (!b) ∨
    ∃ u ∈ U b, g • o (!b) = u • s b • o (!b)
  fix : ∀ b, s b • o b = o b
  start : v 0 = o false
  middle : ∀ i, i ≤ 8 → w i • o (oddSide i) = v i
  back : ∀ i, i ≤ 8 → w i • o (!oddSide i) = v (if i=0 then 1 else i-1)
  forward : ∀ i, 0 < i → i < 8 → w i • s (oddSide i) • o (!oddSide i) = v (i+1)
  rank : ∀ i, i ≤ 8 → h (oddSide i) (v i) = i
  stable : ∀ p ∈ P, ∀ b z, h b (p • z) = h b z
  root : ∀ p ∈ P, p • o false = o false
  triangular : ∀ i, i ≤ 8 → ∀ u ∈ U (oddSide i), w i * u * (w i)⁻¹ ∈ P
  ends : ∀ i, i = 0 ∨ i = 8 → w i * s (oddSide i) * (w i)⁻¹ ∈ P

namespace Apartment
variable (A : Apartment G X)

def Covered (b : Bool) (z : X) :=
  ∃ i ≤ 8, oddSide i = b ∧ ∃ p ∈ A.P, z = p • A.v i

theorem label {b : Bool} {z : X} (c : A.Covered b z) :
    A.h b z ≤ 8 ∧ oddSide (A.h b z) = b ∧ (A.h b z = 0 → z = A.o false) := by
  obtain ⟨i,hi,rfl,p,hp,rfl⟩ := c
  rw [A.stable _ hp,A.rank i hi]
  refine ⟨hi,rfl,fun h => ?_⟩
  · rw [h,A.start,A.root _ hp]

theorem neighbors {i : ℕ} {p g : G} (hi : i ≤ 8) (hp : p ∈ A.P)
    (eq : g • A.o (oddSide i) = p • A.v i) :
    g • A.o (!oddSide i) = p • A.v (if i=0 then 1 else i-1) ∨
    ∃ t ∈ A.P, g • A.o (!oddSide i) = t • A.v (if i=8 then 7 else i+1) := by
  have z : ((p*A.w i)⁻¹*g) • A.o (oddSide i) = A.o (oddSide i) := by
    rw [mul_smul,eq,inv_smul_eq_iff,mul_smul,A.middle i hi]
  rcases A.split _ _ z with h|⟨u,hu,h⟩
  · left
    rw [mul_smul,inv_smul_eq_iff,mul_smul,A.back i hi] at h
    exact h
  right
  have ht := A.triangular i hi u hu
  let t := p*(A.w i*u*(A.w i)⁻¹)
  have ht' : t ∈ A.P := A.P.mul_mem hp ht
  have e : g • A.o (!oddSide i) = t • A.w i • A.s (oddSide i) • A.o (!oddSide i) := by
    rw [mul_smul,inv_smul_eq_iff] at h
    rw [h]
    simp [t,mul_smul]
  by_cases q : i=0 ∨ i=8
  · refine ⟨t*(A.w i*A.s (oddSide i)*(A.w i)⁻¹),A.P.mul_mem ht' (A.ends i q),?_⟩
    rw [e,show (if i=8 then 7 else i+1) = (if i=0 then 1 else i-1) by split_ifs <;> omega,
      ← A.back i hi]
    simp [mul_smul]
  · exact ⟨t,ht',by rw [e,ite_eq_right (by omega : i ≠ 8),A.forward i (by omega) (by omega)]⟩

theorem next {i : ℕ} {p g : G} (hi : i ≤ 8) (hp : p ∈ A.P)
    (eq : g • A.o (oddSide i) = p • A.v i) :
    let y := g • A.o (!oddSide i)
    let k := A.h (!oddSide i) y
    A.Covered (!oddSide i) y ∧ (k+1=i ∨ i+1=k) ∧
      (i < 8 → k+1=i → y = p • A.v (i-1)) := by
  have aux (j : ℕ) (hj : j ≤ 8) (near : j+1=i ∨ i+1=j) (t : G) (ht : t ∈ A.P) :
      A.Covered (!oddSide i) (t • A.v j) ∧ A.h (!oddSide i) (t • A.v j) = j := by
    have side : oddSide j = !oddSide i := by
      rcases near with rfl|rfl <;> simp [otherSide]
    exact ⟨⟨j,hj,side,t,ht,rfl⟩,by rw [← side,A.stable _ ht,A.rank j hj]⟩
  dsimp only
  rcases A.neighbors hi hp eq with h|⟨t,ht,h⟩
  · rw [h]
    split
    · subst i
      obtain ⟨c,d⟩ := aux 1 (by decide) (by decide) p hp
      rw [d]
      exact ⟨c,by omega,by omega⟩
    · obtain ⟨c,d⟩ := aux (i-1) (by omega) (by omega) p hp
      rw [d]
      exact ⟨c,by omega,fun _ _ => rfl⟩
  · rw [h]
    split
    · subst i
      obtain ⟨c,d⟩ := aux 7 (by decide) (by decide) t ht
      exact ⟨c,by omega,by omega⟩
    · obtain ⟨c,d⟩ := aux (i+1) (by omega) (by omega) t ht
      exact ⟨c,by omega,by omega⟩

theorem step {b : Bool} {g : G} (c : A.Covered b (g • A.o b)) :
    A.Covered (!b) (g • A.o (!b)) ∧
    (A.h (!b) (g • A.o (!b)) + 1 = A.h b (g • A.o b) ∨
     A.h b (g • A.o b) + 1 = A.h (!b) (g • A.o (!b))) := by
  obtain ⟨i,hi,rfl,p,hp,h⟩ := c
  have e := A.next hi hp h
  rw [h,A.stable _ hp,A.rank i hi]
  exact ⟨e.1,e.2.1⟩

theorem cover (g : G) (b : Bool) : A.Covered b (g • A.o b) := by
  induction A.gen g generalizing b with
  | one =>
    have c : A.Covered false ((1:G) • A.o false) :=
      ⟨0,by decide,rfl,1,A.P.one_mem,by rw [A.start]⟩
    cases b
    · exact c
    · exact (A.step c).1
  | @append g t i _ h ih =>
    have c : A.Covered i ((g*t) • A.o i) := by rw [mul_smul,h]; exact ih i
    by_cases e : b=i
    · exact e.symm ▸ c
    · rw [show b = !i by cases b <;> cases i <;> simp_all]
      exact (A.step c).1

theorem vertex {b : Bool} (z : orbit G (A.o b)) : A.Covered b z.val := by
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp z.property
  rw [← hg]
  exact A.cover g b

theorem descend {b : Bool} {z : X} (c : A.Covered b z)
    (pos : 0 < A.h b z) (lt : A.h b z < 8) :
    ∃ g : G, g • A.o b = z ∧ A.h (!b) (g • A.o (!b))+1=A.h b z ∧
      ∀ a : G, a • A.o b = z → A.h (!b) (a • A.o (!b))+1=A.h b z →
        a • A.o (!b) = g • A.o (!b) := by
  obtain ⟨i,hi,rfl,p,hp,rfl⟩ := c
  rw [A.stable _ hp,A.rank i hi] at pos lt ⊢
  have prev : oddSide (i-1) = !oddSide i := by
    have e := otherSide (i-1)
    rw [Nat.sub_add_cancel pos] at e
    rw [e,Bool.not_not]
  have eq : (p*A.w i) • A.o (!oddSide i) = p • A.v (i-1) := by
    rw [mul_smul,A.back i hi,ite_eq_right (by omega : i ≠ 0)]
  refine ⟨p*A.w i,by rw [mul_smul,A.middle i hi],?_,?_⟩
  · rw [eq,← prev,A.stable _ hp,A.rank _ (by omega)]
    omega
  · intro a ha d
    rw [eq]
    exact (A.next hi hp ha).2.2 lt d

end Apartment
end PartialEFT.Suzuki
