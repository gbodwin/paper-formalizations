import Mathlib.Data.Nat.ModEq
set_option autoImplicit false

namespace Modular21
/-- Source condition at L669–672. The two independent coordinates of
an imbalanced product may use different moduli and label sets. -/
structure Alphabet (l : ℕ) where
  modulus : ℕ
  letter : ℕ → Prop
  positive : ∀ a, letter a → 0 < a
  bound : ∀ a, letter a → l*a ≤ modulus
  free : ∀ a, letter a → ∀ s : List ℕ, s.length=l → (∀ b ∈ s, letter b) →
    s.sum=l*a → ∀ b ∈ s, b=a

namespace Alphabet
variable {l i j k a b u v w : ℕ} (F : Alphabet l)

def pos (x a i : ℕ) := (x+i*a)%F.modulus

def Move (i u j v : ℕ) := ∃ s : List ℕ, i+s.length=j ∧
  (∀ b ∈ s, F.letter b) ∧ (u+s.sum ≡ v [MOD F.modulus])

theorem stay (x i : ℕ) : F.Move i x i x := ⟨[],by simp,by simp,by simp [Nat.ModEq]⟩
theorem step (x i : ℕ) (h : F.letter a) :
    F.Move i x (i+1) ((x+a)%F.modulus) :=
  ⟨[a],rfl,by simpa using h,by simp [Nat.ModEq]⟩
theorem join (p : F.Move i u j v) (q : F.Move j v k w) : F.Move i u k w := by
  obtain ⟨s,f,l1,e⟩ := p
  obtain ⟨t,g,l2,r⟩ := q
  refine ⟨s++t,by rw [List.length_append,← Nat.add_assoc,f,g],fun z h =>
    (List.mem_append.mp h).elim (l1 z) (l2 z),?_⟩
  rw [List.sum_append,← Nat.add_assoc]
  exact (e.add_right _).trans r

theorem size (s : List ℕ) (h : ∀ b ∈ s, F.letter b) :
    s.length ≤ s.sum ∧ l*s.sum ≤ s.length*F.modulus := by
  induction s with
  | nil => simp
  | cons b s ih =>
    have g := h b (by simp)
    obtain ⟨m,n⟩ := ih (fun c q => h c (List.mem_cons_of_mem _ q))
    rw [List.length_cons,List.sum_cons,Nat.mul_add,Nat.succ_mul]
    have := F.positive b g
    have := F.bound b g
    omega

theorem noWrap {x y p : ℕ} (h : x ≡ y [MOD p]) (hx : 0<x) (hy : 0<y)
    (gx : x ≤ p) (gy : y ≤ p) : x=y := by
  have z : x-1 ≡ y-1 [MOD p] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=p) 1)
    rwa [Nat.sub_add_cancel hx,Nat.sub_add_cancel hy]
  have := z.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem constant (hl : 0<l) (ha : F.letter a) (s : List ℕ) (h : s.length=l)
    (g : ∀ b ∈ s, F.letter b) (v : s.sum ≡ l*a [MOD F.modulus]) :
    ∀ b ∈ s, b=a := by
  obtain ⟨p,q⟩ := F.size s g
  rw [h] at q
  have f := Nat.le_of_mul_le_mul_left q hl
  exact F.free a ha s h g (noWrap v (by omega) (Nat.mul_pos hl (F.positive a ha)) f (F.bound a ha))

theorem through (hl : 0<l) (ha : F.letter a)
    (p : F.Move 0 u i v) (q : F.Move i v l (F.pos u a l)) (bv : v < F.modulus) :
    i ≤ l ∧ v = F.pos u a i := by
  obtain ⟨s,h,r,e⟩ := p
  obtain ⟨t,g,z,f⟩ := q
  have eq : (s++t).sum ≡ l*a [MOD F.modulus] := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl u)
    rw [List.sum_append,← Nat.add_assoc]
    apply ((e.add_right _).trans f).trans
    simp [pos,Nat.ModEq]
  have d := F.constant hl ha (s++t) (by rw [List.length_append]; omega)
    (fun b w => (List.mem_append.mp w).elim (r b) (z b)) eq
  have same : s = List.replicate i a := List.eq_replicate_iff.mpr
    ⟨by omega,fun b w => d b (List.mem_append.mpr (Or.inl w))⟩
  rw [same,List.sum_replicate_nat] at e
  exact ⟨by omega,by unfold pos; exact ((show (u+i*a)%F.modulus=v%F.modulus from e).trans
    (Nat.mod_eq_of_lt bv)).symm⟩

theorem advances (ha : F.letter a) (x i : ℕ) :
    F.Move i (F.pos x a i) (i+1) (F.pos x a (i+1)) := by
  have s := F.step (F.pos x a i) i ha
  simpa only [pos,Nat.succ_mul,← Nat.add_assoc,Nat.mod_add_mod] using s

theorem uniqueEdge (hl : 2 ≤ l) (ha : F.letter a) (hb : F.letter b)
    (hu : u < F.modulus) (hv : v < F.modulus)
    (x : F.pos u a i = F.pos v b i) (y : F.pos u a (i+1) = F.pos v b (i+1)) :
    u=v ∧ a=b := by
  change u+i*a ≡ v+i*b [MOD F.modulus] at x
  change u+(i+1)*a ≡ v+(i+1)*b [MOD F.modulus] at y
  rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc] at y
  have la := (Nat.mul_le_mul_right a hl).trans (F.bound _ ha)
  have lb := (Nat.mul_le_mul_right b hl).trans (F.bound _ hb)
  have r := noWrap (x.add_left_cancel y) (F.positive _ ha) (F.positive _ hb) (by omega) (by omega)
  rw [r] at x
  exact ⟨(Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) x).eq_of_lt_of_lt hu hv,r⟩
end Alphabet
end Modular21

namespace Modular21
structure Node where
  row : ℕ
  left : ℕ
  right : ℕ
  deriving DecidableEq

variable {l : ℕ} (F J : Alphabet l) {u v w : Node}
def Edge (u v : Node) := v.row = u.row+1 ∧
  if u.row%2=0 then
    (∃ a, F.letter a ∧ v.left = (u.left+a)%F.modulus) ∧ v.right=u.right
  else
    (∃ b, J.letter b ∧ v.right = (u.right+b)%J.modulus) ∧ v.left=u.left

def Projection (u v : Node) := u.row ≤ v.row ∧
  F.Move ((u.row+1)/2) u.left ((v.row+1)/2) v.left ∧
  J.Move (u.row/2) u.right (v.row/2) v.right

theorem reflexive (u : Node) : Projection F J u u := ⟨le_rfl,F.stay ..,J.stay ..⟩

theorem forward (h : Edge F J u v) : Projection F J u v := by
  obtain ⟨r,e⟩ := h
  unfold Projection
  rw [r]
  split at e
  · obtain ⟨⟨a,g,s⟩,t⟩ := e
    rw [s,t,show (u.row+1+1)/2=(u.row+1)/2+1 by omega,show (u.row+1)/2=u.row/2 by omega]
    exact ⟨by omega,F.step _ _ g,J.stay ..⟩
  obtain ⟨⟨b,g,s⟩,t⟩ := e
  rw [s,t,show (u.row+1+1)/2=(u.row+1)/2 by omega,show (u.row+1)/2=u.row/2+1 by omega]
  exact ⟨by omega,F.stay ..,J.step _ _ g⟩

theorem trans (a : Projection F J u v) (b : Projection F J v w) : Projection F J u w :=
  ⟨a.1.trans b.1,F.join a.2.1 b.2.1,J.join a.2.2 b.2.2⟩

def point (x y a b i : ℕ) : Node :=
  ⟨i,F.pos x a ((i+1)/2),J.pos y b (i/2)⟩

theorem canonical {x y a b : ℕ} (ha : F.letter a) (hb : J.letter b) (i : ℕ) :
    Edge F J (point F J x y a b i) (point F J x y a b (i+1)) := by
  unfold point Edge
  simp only [Alphabet.pos,true_and]
  by_cases he : i%2=0
  · rw [ite_eq_left he]
    refine ⟨⟨a,ha,?_⟩,?_⟩
    · rw [show (i+1+1)/2=(i+1)/2+1 by omega,Nat.succ_mul,← Nat.add_assoc,Nat.mod_add_mod]
    rw [show (i+1)/2=i/2 by omega]
  rw [ite_eq_right he]
  refine ⟨⟨b,hb,?_⟩,?_⟩
  · rw [show (i+1)/2=i/2+1 by omega,Nat.succ_mul,← Nat.add_assoc,Nat.mod_add_mod]
  rw [show (i+1+1)/2=(i+1)/2 by omega]

theorem unique {x y a b : ℕ} (hl : 0<l) (ha : F.letter a) (hb : J.letter b)
    (hx : x < F.modulus) (hy : y < J.modulus)
    (hu : u.left < F.modulus) (hv : u.right < J.modulus)
    (p : Projection F J (point F J x y a b 0) u)
    (s : Projection F J u (point F J x y a b (2*l))) :
    u.row ≤ 2*l ∧ u = point F J x y a b u.row := by
  obtain ⟨_,p1,p2⟩ := p
  obtain ⟨g,s1,s2⟩ := s
  have e : point F J x y a b 0 = ⟨0,x,y⟩ := by
    simp [point,Alphabet.pos,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  rw [e] at p1 p2
  simp only [show (0+1:ℕ)/2=0 by decide] at p1 p2
  simp only [point,show (2*l+1)/2=l by omega,show 2*l/2=l by omega] at s1 s2
  obtain ⟨_,r⟩ := F.through hl ha p1 s1 hu
  obtain ⟨_,t⟩ := J.through hl hb p2 s2 hv
  refine ⟨g,?_⟩
  cases u
  simp only [point,Node.mk.injEq] at *
  exact ⟨trivial,r,t⟩
end Modular21
