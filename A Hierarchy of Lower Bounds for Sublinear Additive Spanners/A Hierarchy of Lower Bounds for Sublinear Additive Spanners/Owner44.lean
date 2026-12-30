import Substitution43
set_option autoImplicit false
namespace Hierarchy.Hop.Weighted
namespace Modular

structure Ray where
  start : ℕ
  label : ℕ

def Legal (p l : ℕ) (r : Ray) := r.start < p ∧ 0 < r.label ∧ l*r.label ≤ p
def pos (p : ℕ) (r : Ray) (t : ℕ) := (r.start + t*r.label) % p

theorem one {p l i j : ℕ} {a b : Ray} (ha : Legal p l a) (hb : Legal p l b)
    (h : i < j) (g : j ≤ l) (x : pos p a i = pos p b i) (y : pos p a j = pos p b j) :
    a = b := by
  obtain ⟨u,v,w⟩ := ha
  obtain ⟨f,r,s⟩ := hb
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le h.le
  have ht : 0 < t := by omega
  change a.start+i*a.label ≡ b.start+i*b.label [MOD p] at x
  change a.start+j*a.label ≡ b.start+j*b.label [MOD p] at y
  rw [e,Nat.add_mul,Nat.add_mul,← Nat.add_assoc,← Nat.add_assoc] at y
  have z := x.add_left_cancel y
  have la := Nat.mul_le_mul_right a.label (show t ≤ l by omega)
  have lb := Nat.mul_le_mul_right b.label (show t ≤ l by omega)
  have pa := Nat.mul_pos ht v
  have pb := Nat.mul_pos ht r
  have sub : t*a.label-1 ≡ t*b.label-1 [MOD p] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=p) 1)
    rwa [Nat.sub_add_cancel pa,Nat.sub_add_cancel pb]
  have eq := sub.eq_of_lt_of_lt (by omega) (by omega)
  have c : a.label = b.label := Nat.eq_of_mul_eq_mul_left ht (by omega)
  rw [c] at x
  have q := (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) x).eq_of_lt_of_lt u f
  cases a;cases b;simp_all

def tick (d i : ℕ) (b : Bool) := if d=0 then i else if b then i/2 else (i+1)/2

theorem steps {l d i j : ℕ} (h : i+2 ≤ j) (w : j ≤ if d=0 then l else 2*l)
    (b : Bool) : tick d i b < tick d j b ∧ tick d j b ≤ l := by
  unfold tick
  cases b <;> split_ifs at * <;> simp_all <;> omega

abbrev Code := Bool → Ray

theorem recover {p l d i j : ℕ} {a b : Code}
    (ha : ∀ c, Legal p l (a c)) (hb : ∀ c, Legal p l (b c))
    (h : i+2 ≤ j) (w : j ≤ if d=0 then l else 2*l)
    (x : ∀ c, pos p (a c) (tick d i c) = pos p (b c) (tick d i c))
    (y : ∀ c, pos p (a c) (tick d j c) = pos p (b c) (tick d j c)) : a=b := by
  funext c
  exact one (ha c) (hb c) (steps h w c).1 (steps h w c).2 (x c) (y c)

theorem fromLabel {p l : ℕ} {a b : Ray} (ha : Legal p l a) (hb : Legal p l b) (i : ℕ)
    (x : pos p a i = pos p b i) (e : a.label = b.label) : a = b := by
  change a.start+i*a.label ≡ b.start+i*b.label [MOD p] at x
  rw [e] at x
  have q := (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) x).eq_of_lt_of_lt ha.1 hb.1
  cases a;cases b;simp_all
end Modular

namespace Cells
variable {V Q : Type} {G : Weighted V} {K l d e : ℕ} {x y : V} {A : Cells G K}
open Modular

theorem nested (A : Cells G K) (h : d ≤ e) (u : A.tag d x = A.tag d y) :
    A.tag e x = A.tag e y := by
  induction e,h using Nat.le_induction with
  | base => exact u
  | succ _ _ ih => exact A.up ih

/-- The root-to-leaf data of the selected modular paths. Times are
measured in the local standard copy, including for a reversed occurrence.
At order one both coordinates repeat the same single-coordinate walk.
The inverse port map reads the parent labels from the child query code.
No injectivity of the interior code in the global query is assumed. -/
structure Queries (A : Cells G K) (l : ℕ) (Q : Type) where
  hit : Q → ℕ → ℕ → Prop
  clock : ℕ → ℕ → ℕ
  modulus : ℕ → ℕ
  coord : ℕ → ℕ → Bool → ℕ
  code : Q → ℕ → Code
  legal : ∀ q d, d < K → ∀ b, Legal (modulus d) l (code q d b)
  outer : ∀ q r, code q (K-1) = code r (K-1) → q = r
  visit : ∀ q d a, d < K → hit q d a →
    clock d a ≤ (if d=0 then l else 2*l) ∧
      ∀ b, pos (modulus d) (code q d b) (tick d (clock d a) b) = coord d a b
  next : ∀ q d a b, d < K → hit q d a → hit q d b → A.above d a = A.above d b →
    clock d b ≤ clock d a+1 → clock d a ≤ clock d b+1 → a=b ∨ A.Link d a b
  parentHit : ∀ q d a, hit q d a → hit q (d+1) (A.above d a)
  readPort : ℕ → ℕ → Code → Bool → ℕ
  assigned : ∀ q d a, d+1 < K → hit q (d+1) a →
    ∀ b, readPort d a (code q d) b = (code q (d+1) b).label

namespace Queries
variable (P : Queries A l Q) {p q : Q}
def Own (q : Q) (x y : V) :=
  ∃ d, A.tag (d+1) x = A.tag (d+1) y ∧ A.tag d x ≠ A.tag d y ∧
    P.hit q d (A.tag d x) ∧ P.hit q d (A.tag d y)

theorem liftCode {d a : ℕ} (hd : d < K) (u : P.hit p d a) (v : P.hit q d a)
    (e : P.code p d = P.code q d) : p=q := by
  by_cases h : d+1 < K
  · have i := P.parentHit _ _ _ u
    have j := P.parentHit _ _ _ v
    apply liftCode h i j
    funext b
    apply fromLabel (P.legal p _ h b) (P.legal q _ h b) (tick (d+1) (P.clock (d+1) (A.above d a)) b)
    · exact ((P.visit _ _ _ h i).2 b).trans ((P.visit _ _ _ h j).2 b).symm
    rw [← P.assigned _ _ _ h i b,← P.assigned _ _ _ h j b,e]
  exact P.outer _ _ (by rwa [show K-1=d by omega])
termination_by K-d

theorem uniqueCode {a b : ℕ} (h : d < K) (u : P.hit p d a) (v : P.hit p d b)
    (w : P.hit q d a) (z : P.hit q d b) (g : A.above d a = A.above d b)
    (n : a ≠ b) (r : ¬A.Link d a b) : p=q := by
  have sep : P.clock d a+2 ≤ P.clock d b ∨ P.clock d b+2 ≤ P.clock d a := by
    by_contra f
    exact (P.next p d a b h u v g (by omega) (by omega)).elim n r
  obtain ⟨i,s⟩ := P.visit _ _ _ h u
  obtain ⟨j,t⟩ := P.visit _ _ _ h v
  have ea := fun c => (s c).trans ((P.visit _ _ _ h w).2 c).symm
  have eb := fun c => (t c).trans ((P.visit _ _ _ h z).2 c).symm
  apply P.liftCode h u w
  rcases sep with y|y
  · exact recover (P.legal p _ h) (P.legal q _ h) y j ea eb
  exact recover (P.legal p _ h) (P.legal q _ h) y i eb ea

theorem lemma44 (long : A.IsLong x y) (u : P.Own p x y) (v : P.Own q x y) : p=q := by
  obtain ⟨d,h,n,r⟩ := long
  obtain ⟨i,f,m,s,t⟩ := u
  obtain ⟨j,g,b,w,z⟩ := v
  have hi : i=d := by
    rcases lt_trichotomy i d with a|a|a
    · exact (n (A.nested a f)).elim
    · exact a
    exact (m (A.nested a h)).elim
  have hj : j=d := by
    rcases lt_trichotomy j d with a|a|a
    · exact (n (A.nested a g)).elim
    · exact a
    exact (b (A.nested a h)).elim
  subst i;subst j
  exact P.uniqueCode (lt_of_not_ge (fun a => n (A.top a))) s t w z
    (by rw [A.parent,A.parent,h]) n r
end Queries
end Cells
end Hierarchy.Hop.Weighted
