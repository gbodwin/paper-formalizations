prelude
import Approximate
namespace Coins
open JointCover Rounding Fabric
variable {A Z X : Type} [DecidableEq A] {pool : List A} {a c : A} {b : Nat}

def coins (b : Nat) := true :: List.replicate (b-1) false
def space (b : Nat) (pool : List A) := draw false (coins b) pool
theorem size (hb : 0 < b) (pool : List A) :
    (space b pool).length = b^pool.length := by
  rw [space,length_draw,show (coins b).length = b by simp [coins]; omega]

def Away (a : A) {Y : Type} (F : (A → Bool) → Y) :=
  ∀ f g, (∀ x, x ≠ a → f x = g x) → F f = F g

theorem heads (hb : 0 < b) (ha : a ∈ pool) {F : (A → Bool) → Nat} (away : Away a F) :
    mass (space b pool) (fun f => if f a then F f else 0)*b = mass (space b pool) F := by
  induction pool generalizing F with
  | nil => contradiction
  | cons x xs ih =>
    let put := fun i (f : A → Bool) y => if y = x then i else f y
    rw [space,draw,mjoin,mjoin]
    simp only [mapMass]
    by_cases h : a = x
    · subst x
      have he (i : Bool) (f : A → Bool) : F (put i f) = F (put true f) :=
        away _ _ fun y hy => by simp [put,hy]
      change mass (coins b) (fun i => mass (space b xs)
        (fun f => if put i f a then F (put i f) else 0))*b =
          mass (coins b) (fun i => mass (space b xs) (fun f => F (put i f)))
      have h' (i : Bool) (f : A → Bool) : put i f a = i := by simp [put]
      simp only [he,h',mconst]
      rw [show (coins b).length = b by simp [coins]; omega]
      have hz : mass (List.replicate (b-1) false) (fun i =>
          mass (space b xs) fun f => if i then F (put true f) else 0) = 0 := by
        rw [Host.list_congr (g := fun _ => 0) (fun i hi => by
          have := (List.mem_replicate.mp hi).2
          subst i; simp [mconst]),mconst,Nat.mul_zero]
      rw [coins,mcons,hz,Nat.add_zero,Nat.mul_comm]
      rfl
    · rw [← mscale]
      apply Host.list_congr
      intro i _
      have hav : Away a (fun f => F (put i f)) := by
        intro f g he
        exact away _ _ fun y hy => by simp [put,he y hy]
      simpa [space,put,h] using ih ((List.mem_cons.mp ha).resolve_left h) hav

theorem both (hb : 0 < b) (ha : a ∈ pool) (hc : c ∈ pool) (ne : c ≠ a)
    {F : (A → Bool) → Nat} (h1 : Away a F) (h2 : Away c F) :
    mass (space b pool) (fun f => if f a && f c then F f else 0)*(b*b) =
      mass (space b pool) F := by
  have h : Away a (fun f => if f c then F f else 0) :=
    fun f g he => by simp only [he c ne,h1 _ _ he]
  rw [← Nat.mul_assoc]
  have eq (f : A → Bool) : (if f a && f c then F f else 0) =
      if f a then (if f c then F f else 0) else 0 := by cases f a <;> simp
  simp only [eq]
  rw [heads hb ha h,heads hb hc h2]

def Trials (xs : List X) (zs : List Z) (p : Z → X → Bool) (b : Nat) :=
  ∀ z ∈ zs, ∀ F : X → Nat,
    (∀ f g, (∀ w ∈ zs, w ≠ z → p w f = p w g) → F f = F g) →
    mass xs (fun f => if p z f then F f else 0)*b = mass xs F

variable {xs : List X} {zs : List Z} {p : Z → X → Bool}
theorem trials (hb : 0 < b) {u : Z → A} (hu : ∀ z ∈ zs, u z ∈ pool)
    (hi : ∀ z ∈ zs, ∀ w ∈ zs, w ≠ z → u w ≠ u z) :
    Trials (space b pool) zs (fun z f => f (u z)) b :=
  fun z hz _ h => heads hb (hu z hz) (fun f g he =>
    h f g (fun w hw hn => he _ (hi z hz w hw hn)))

theorem double (hb : 0 < b) {u v : Z → A}
    (hu : ∀ z ∈ zs, u z ∈ pool) (hv : ∀ z ∈ zs, v z ∈ pool)
    (hi : ∀ z ∈ zs, ∀ w ∈ zs, w ≠ z → u w ≠ u z)
    (hj : ∀ z ∈ zs, ∀ w ∈ zs, w ≠ z → v w ≠ v z)
    (hd : ∀ z ∈ zs, ∀ w ∈ zs, v w ≠ u z) :
    Trials (space b pool) zs (fun z f => f (u z) && f (v z)) (b*b) := by
  intro z hz F h
  apply both hb (hu z hz) (hv z hz) (hd z hz z hz)
  · exact fun f g he => h f g fun w hw hn => by simp only [he _ (hi z hz w hw hn),he _ (hd z hz w hw)]
  · exact fun f g he => h f g fun w hw hn => by simp only [he _ (Ne.symm (hd w hw z hz)),he _ (hj z hz w hw hn)]
end Coins
