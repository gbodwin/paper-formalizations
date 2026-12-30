import Traverse
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (p : Label F ≃ X) (s : Label J ≃ Y)
  (B : Basis V left right A d r)

def child (q : Query F J) := (p q.a,s q.b)
def gate (f : Site F J × Site F J → Prop) (i : ℕ) (x : Site F J) (z : X × Y) :=
  ∀ q : Query F J, child F J p s q=z → site F J q i=x → f (request F J q)
def inner (f : Site F J × Site F J → Prop) : Local F J V :=
  fun i x => B.mask (gate F J p s f i x)

theorem recover {x y : Fin F.modulus} {a : Label F} {i}
    (e : atTime F x a i=atTime F y a i) : x=y := by
  have h : x.val+i*a.val.val ≡ y.val+i*a.val.val [MOD F.modulus] := congrArg Fin.val e
  have m := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h
  exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using m)

theorem owner {q w : Query F J} {i} (e : child F J p s w = child F J p s q)
    (g : site F J w i=site F J q i) : w=q := by
  rcases w with ⟨x,a,b⟩
  rcases q with ⟨y,c,d⟩
  obtain ⟨h,k⟩ := Prod.mk.inj e
  obtain rfl : a=c := p.injective h
  obtain rfl : b=d := s.injective k
  obtain rfl : x=y := Prod.ext (recover F (Prod.mk.inj g).1) (recover J (Prod.mk.inj g).2)
  rfl

def decode (z : Site F J × ↥A) : Query F J := ⟨z.1,p.symm z.2.val.1,s.symm z.2.val.2⟩
def chosen (A : Finset (X × Y)) := Finset.univ.image
  (fun z : Site F J × ↥A => request F J (decode F J p s z))

theorem selected {w} (e : w ∈ chosen F J p s A) :
    ∃ q : Query F J, w = request F J q ∧ child F J p s q ∈ A := by
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp e
  exact ⟨_,rfl,by simp [child,decode]⟩

theorem number (hl : 2≤l) :
    (chosen F J p s A).card=F.modulus*J.modulus*A.card := by
  unfold chosen
  rw [Finset.card_image_of_injective]
  · simp [Site]
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  obtain ⟨rfl,v⟩ := Prod.mk.inj e
  exact Prod.ext rfl (Subtype.ext (Prod.ext
    (p.symm.injective (distinguish F (by omega) _ (Prod.mk.inj v).1))
    (s.symm.injective (distinguish J (by omega) _ (Prod.mk.inj v).2))))

def product (t : ℕ) (f : Site F J × Site F J → Prop) := graph F J P t (inner F J p s B f)
theorem more {f g : Site F J × Site F J → Prop} (h : ∀ z, f z → g z)
    (u v : Expanded F J t V) (e : product F J P p s B t f u v) :
    product F J P p s B t g u v := by
  have m {a b} (k : Piece F J P t (inner F J p s B f) a b) :
      Piece F J P t (inner F J p s B g) a b := by
    cases k with
    | part j => exact .part j
    | inner i j y =>
      exact .inner i j (B.mono _ _ (fun _ z q r l => h _ (z q r l)) _ _ y)
  exact e.imp m m
end Tower
end
