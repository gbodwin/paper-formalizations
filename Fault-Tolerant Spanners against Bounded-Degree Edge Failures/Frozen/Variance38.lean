prelude
import Absence38
namespace Isolate38
open LocalGraph JointCover Fabric Sample Coins
variable {n b : Nat}
theorem mean (hb : 0 < b) :
    mass (samples n b) (fun f => isolated f*b^(n-1)) =
      (samples n b).length*(n*(b-1)^(n-1)) := by
  rw [mscale,show mass (samples n b) isolated =
    mass (vs n) (fun x => mass (samples n b) (ind x)) from
      swapMass (samples n b) (vs n) (fun f x => ind x f),← mscale]
  simp only [first hb,mconst,size]
  ac_rfl

theorem rowSum (hb : 0 < b) (x : V n) :
    let l := samples n b
    let d := b^(n-1)
    let u := (b-1)^(n-1)
    mass (vs n) (fun y => mass l (fun f => ind x f*ind y f) * (d*d) * (b-1)) ≤
      l.length*u*d*(b-1) + n*(l.length*(u*u)*b) := by
  intro l d u
  let z := l.length*u*d*(b-1)
  let w := l.length*(u*u)*b
  apply Nat.le_trans (m := mass (vs n) (fun y => hit x y * z + w))
  · apply mono
    intro y _
    by_cases he : x = y
    · subst y
      simp only [hit,↓reduceIte,Nat.one_mul]
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      have eq (f : State n) : ind x f * ind x f = ind x f := by
        unfold ind bit
        split <;> decide
      simp only [eq,← Nat.mul_assoc]
      rw [show mass l (ind x)*d = l.length*u from first hb x]
      exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_of_eq (pairLaw hb he)) (Nat.le_add_left _ _)
  · rw [mplus,mscale,mconst,LocalGraph.size]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _ (oneHit (LocalGraph.nd n) x))
      (Nat.le_of_eq (Nat.one_mul _))) (Nat.le_refl _)

theorem second (hb : 0 < b) :
    let l := samples n b
    let d := b^(n-1)
    let m := n*(b-1)^(n-1)
    mass l (fun f => (isolated f*d)*(isolated f*d))*(b-1) ≤
      l.length*m*d*(b-1) + l.length*(m*m)*b := by
  intro l d m
  let p := vs n
  let u := (b-1)^(n-1)
  have eq (f : State n) : (isolated f*d)*(isolated f*d) =
      mass p (fun x => mass p (fun y => ind x f*ind y f))*(d*d) := by
    simp only [WalkMix.left,mscale]
    unfold isolated p
    ac_rfl
  simp only [eq,mscale]
  rw [swapMass l p (fun f x => mass p (fun y => ind x f*ind y f))]
  simp only [swapMass l p (fun f y => ind _ f*ind y f)]
  rw [← mscale,← mscale]
  apply Nat.le_trans (m := mass p (fun _ => l.length*u*d*(b-1) + n*(l.length*(u*u)*b)))
  · apply mono
    intro x _
    rw [← mscale,← mscale]
    exact rowSum hb x
  · rw [mconst,show p.length = n from LocalGraph.size _,Nat.mul_add]
    unfold m u
    exact Nat.le_of_eq (by ac_rfl)

theorem square (x m : Nat) : 2*m*x ≤ x*x+m*m := by
  rcases Nat.le_total x m with h|h
  · rw [Nat.mul_assoc]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm a x]
    omega
  · rw [Nat.mul_assoc]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm a m]
    omega

theorem quadratic {X : Type} {l : List X} {Z : X → Nat} {m : Nat}
    (h : mass l Z = l.length*m) (P : X → Prop) (hz : ∀ x, P x → Z x = 0) :
    count l P * (m*m) + l.length*(m*m) ≤ mass l (fun x => Z x*Z x) := by
  have h1 : mass l (fun x => bit (P x)*(m*m)+2*m*Z x) ≤
      mass l (fun x => Z x*Z x + m*m) := by
    apply mono
    intro x _
    by_cases hh : P x
    · simp [hh,hz x hh]
    · simpa [hh] using square (Z x) m
  rw [mplus,mscale,WalkMix.left,h,mplus,mconst] at h1
  rw [show 2*m*(l.length*m) = 2*(l.length*(m*m)) by ac_rfl] at h1
  unfold count;omega
end Isolate38
