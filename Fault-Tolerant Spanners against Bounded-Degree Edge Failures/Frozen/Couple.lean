prelude
import SharpScale
namespace PairLaw
open LocalGraph JointCover Rounding Fabric Coins
variable {A X : Type} [DecidableEq A] {P Q b : Nat}
abbrev Seed := Bool × Bool
def mix (s : Seed) := s.1 || s.2
def pair (b P Q : Nat) :=
  List.replicate (2*Q-b*P) (true,true) ++ List.replicate (b*P-Q) (true,false) ++
  List.replicate (b*P-Q) (false,true) ++ List.replicate (b*Q-b*P) (false,false)
def toss (P Q : Nat) := List.replicate P true ++ List.replicate (Q-P) false
def ER (n P Q : Nat) := draw false (toss P Q) (allPairs n)
structure Span (b P Q : Nat) : Prop where
  even : ∃ e, b=2*e
  lo : Q ≤ b*P
  hi : b*P ≤ 2*Q
  p : 0 < P
  q : P ≤ Q

theorem choose (hp : 0 < P) (hq : P ≤ Q) : ∃ b, Span b P Q := by
  by_cases h : Q ≤ 2*P
  · exact ⟨2,⟨1,rfl⟩,h,by omega,hp,hq⟩
  let e := Q/(2*P)
  have he : e*(2*P) ≤ Q := Nat.div_mul_le_self _ _
  have hh : Q < 2*P*(e+1) := Nat.lt_mul_div_succ Q (by omega)
  refine ⟨2*(e+1),⟨_,rfl⟩,by rw [Nat.mul_right_comm]; omega,?_,hp,hq⟩
  rw [Nat.mul_right_comm,Nat.mul_add,Nat.mul_comm _ e,Nat.mul_one];omega

theorem Span.bp (s : Span b P Q) : 0 < b := by
  have := s.p
  have := s.q
  have h := s.lo
  apply Nat.lt_of_not_ge;intro hz
  rw [Nat.eq_zero_of_le_zero hz,Nat.zero_mul] at h
  omega

theorem rep (k : Nat) (x : X) (w : X → Nat) :
    mass (List.replicate k x) w = k*w x := by
  induction k <;> simp_all [List.replicate_succ,Nat.succ_mul,Nat.add_comm]

theorem append (l r : List X) (w : X → Nat) :
    mass (l ++ r) w = mass l w + mass r w := by simp [mass]

def Marginal (l : List Seed) (g : Seed → Bool) (c : Nat) (r : List Bool) :=
  g (false,false) = false ∧ ∀ w : Bool → Nat, mass l (fun i => w (g i)) = c*mass r w

theorem marginals (s : Span b P Q) :
    Marginal (pair b P Q) Prod.fst Q (coins b) ∧
    Marginal (pair b P Q) Prod.snd Q (coins b) ∧
    Marginal (pair b P Q) mix b (toss P Q) := by
  have hl := s.lo
  have hh := s.hi
  have h := Nat.mul_le_mul_left b s.q
  have he : Q*(b-1)=b*Q-Q := by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm Q]
  have hd : b*(Q-P)=b*Q-b*P := Nat.mul_sub _ _ _
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,⟨rfl,?_⟩⟩ <;> intro w
  all_goals
    simp only [pair,append,rep,coins,mcons,toss,mix,Bool.true_or,Bool.false_or,
      Nat.mul_add,← Nat.mul_assoc,he,hd]

    have a := congrArg (fun x => x*w true) (show 2*Q-b*P+(b*P-Q)=Q by omega)
    have c := congrArg (fun x => x*w false) (show b*P-Q+(b*Q-b*P)=b*Q-Q by omega)
    have d := congrArg (fun x => x*w true) (show Q+(b*P-Q)=b*P by omega)
    simp only [Nat.add_mul] at a c d
    omega

theorem product {l : List Seed} {r : List Bool} {g : Seed → Bool} {c : Nat}
    (h : Marginal l g c r) (xs : List A) (w : (A → Bool) → Nat) :
    mass (draw (false,false) l xs) (fun f => w (fun x => g (f x))) =
      c^xs.length * mass (draw false r xs) w := by
  induction xs generalizing w with
  | nil => simp [draw,h.1]
  | cons a xs ih =>
    rw [draw,draw,mjoin,mjoin]
    simp only [mapMass]
    have he (i : Seed) (f : A → Seed) :
        (fun y => g (if y = a then i else f y)) =
        (fun y => if y = a then g i else g (f y)) := by funext y;split <;> rfl
    simp only [he]
    let F := fun i (f : A → Bool) => w (fun y => if y=a then i else f y)
    have hh (i : Seed) := ih (F (g i))
    unfold F at hh
    simp only [hh,WalkMix.left]
    rw [h.2 (fun i => mass (draw false r xs) (F i)),List.length_cons,Nat.pow_succ,Nat.mul_assoc]
end PairLaw
