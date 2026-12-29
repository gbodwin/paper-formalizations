prelude
import Approximate
/-! Independent draws with unequal alphabets. Repetitions count as tickets. -/
namespace Tickets
open JointCover Host Fabric Rounding
variable {A I : Type} [DecidableEq A]

def put (a : A) (i : I) (f : A → I) (b : A) := if b = a then i else f b

def law (d : I) (p : A → List I) : List A → List (A → I)
  | [] => [fun _ => d]
  | a::xs => (p a).flatMap fun i => (law d p xs).map (put a i)

variable {xs : List A} {p : A → List I} {d : I}

theorem step (a : A) (xs : List A) (d : I) (p : A → List I) :
    (law d p (a::xs)).length = (p a).length * (law d p xs).length := by
  rw [law,List.length_flatMap]
  simpa [mass] using mconst (p a) (law d p xs).length

theorem pos (d : I) (h : ∀ a ∈ xs, 0 < (p a).length) : 0 < (law d p xs).length := by
  induction xs with
  | nil => exact Nat.zero_lt_succ _
  | cons a xs ih =>
    rw [step]
    exact Nat.mul_pos (h _ List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem legal {f : A → I} (hf : f ∈ law d p xs) : ∀ a ∈ xs, f a ∈ p a := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [law] at hf
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    intro a ha
    unfold put
    split
    next he => exact he.symm ▸ hi
    next he => exact ih hg _ ((List.mem_cons.mp ha).resolve_left he)

theorem leftScale {X : Type} (l : List X) (w : X → Nat) (n : Nat) :
    mass l (fun x => n * w x) = n * mass l w := by
  rw [Nat.mul_comm n,← mscale]
  exact list_congr fun _ _ => Nat.mul_comm _ _

theorem marginal (d : I) (p : A → List I) {a : A} (ha : a ∈ xs) (w : I → Nat) :
    mass (law d p xs) (fun f => w (f a)) * (p a).length =
      mass (p a) w * (law d p xs).length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [step,law,mjoin]
    by_cases h : a = x
    · subst x
      simp only [mapMass,put,ite_true,mconst,leftScale]
      ac_rfl
    · simp only [mapMass,put,h,ite_false,mconst]
      rw [Nat.mul_assoc,ih ((List.mem_cons.mp ha).resolve_left h)]
      ac_rfl

def read {J : Type} (key : J → A) (f : J → A → I) (j : J) := f j (key j)

/-- Equality of normalized expectations for every statistic on the full assignment. -/
theorem transfer {J : Type} [DecidableEq J] (key : J → A) (d : I) (p : A → List I)
    {jobs : List J} (hk : ∀ j ∈ jobs, key j ∈ xs) (w : (J → I) → Nat) :
    let big := draw (fun _ => d) (law d p xs) jobs
    let small := law d (fun j => p (key j)) jobs
    mass big (fun f => w (read key f)) * small.length =
      mass small w * big.length := by
  let S := law d p xs
  let z := fun _ : A => d
  let q := fun j => p (key j)
  induction jobs generalizing w with
  | nil => rfl
  | cons j js ih =>
    let X := draw z S js
    let Y := law d q js
    have hx : (draw z S (j::js)).length = S.length * X.length := by
      unfold X
      rw [length_draw,length_draw,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    have lift (i : A → I) (f : J → A → I) :
        read key (put j i f) = put j (i (key j)) (read key f) := by
      funext k
      by_cases he : k = j <;> simp [put,read,he]
    let cost := fun i => mass Y (fun g => w (put j i g))
    have unit (i : A → I) :
        mass X (fun f => w (read key (put j i f))) * Y.length =
        cost (i (key j)) * X.length := by
      simp only [lift]
      exact ih (fun b hb => hk b (List.mem_cons_of_mem _ hb)) (fun g => w (put j (i (key j)) g))
    change mass (draw z S (j::js)) _ * (law d q (j::js)).length =
      mass (law d q (j::js)) w * (draw z S (j::js)).length
    rw [hx,step,draw,law,mjoin,mjoin]
    simp only [mapMass]
    change mass S (fun i => mass X (fun f => w (read key (put j i f)))) *
      ((q j).length * Y.length) = mass (q j) cost * (S.length * X.length)
    rw [Nat.mul_comm (q j).length,← Nat.mul_assoc,← mscale]
    rw [list_congr (g := fun i => cost (i (key j))*X.length) (fun i _ => unit i),mscale]
    have hm : mass S (fun i => cost (i (key j))) * (q j).length =
        mass (q j) cost * S.length := marginal d p (hk _ List.mem_cons_self) cost
    rw [Nat.mul_assoc,Nat.mul_comm X.length,← Nat.mul_assoc,hm,Nat.mul_assoc]

end Tickets
