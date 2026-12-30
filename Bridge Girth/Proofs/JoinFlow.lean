import FlowFinal
set_option autoImplicit false
namespace Bridge.Clean.Flow
open scoped Classical
open Offline Offline.Three Offline.Forest Offline.Forest.Vertex Matching
variable {V : Type} {G Y : V → V → Prop} {d : V × V} {b n p k N T K : Nat}
    {s : List Row} {D : Pad} {v : List (V × V)}

namespace Join
variable {S : V → Prop} {x y : V} {vs : List V}

inductive Split (G : Net V) (vs : List V) : V × Bool → V × Bool → Prop
| pay {x : V} : x∈vs → Split G vs (x,false) (x,true)
| move {x y : V} : G x y → Split G vs (x,true) (y,false)

def token (S : V → Prop) : Net (V × Bool) := fun x _ => x.2=true ∨ S x.1

def Route (G : Net V) (vs : List V) (S : V → Prop) (x y : V) :=
  x∈vs ∧ S x ∧ ∃ l, Travel (fun a b => G a b ∧ b∈vs ∧ S b) x y l

theorem forward (p : Route G vs S x y) :
    ∃ l, Travel (fun a b => Split G vs a b ∧ token S a b) (x,false) (y,true) l := by
  obtain ⟨i,h,_,w⟩ := p
  induction w with
  | nil => exact ⟨_,.step ⟨.pay i,.inr h⟩ (.nil _)⟩
  | step q _ ih =>
    obtain ⟨l,u⟩ := ih q.2.1 q.2.2
    exact ⟨_,.step ⟨.pay i,.inr h⟩ (.step ⟨.move q.1,.inl rfl⟩ u)⟩

theorem back {R : Net (V × Bool)}
    (p : Travel (fun a b => Split G vs a b ∧ R a b) (x,false) (y,true) k) :
    Route G vs (fun i => R (i,false) (i,true)) x y := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    cases p with
    | step e w =>
      obtain ⟨e,h⟩ := e
      cases e with
      | pay i =>
        refine ⟨i,h,?_⟩
        cases w with
        | nil => exact ⟨0,.nil _⟩
        | step q t =>
          obtain ⟨g,_⟩ := q
          cases g with
          | move r =>
            obtain ⟨j,m,l,u⟩ := ih _ (by omega) t
            exact ⟨l+1,.step ⟨r,j,m⟩ u⟩

def pair (d : V × V) := ((d.1,false),(d.2,true))
def join (x : V) := ((x,false),(x,true))

def capacity (b : Nat) (cap : V → Nat) : V × Bool → V × Bool → Nat :=
  fun x _ => if x.2 then b else cap x.1

theorem routeFlow {cap : V → Nat} {F : List (V → Prop)}
    (len : F.length=b) (valid : ∀ S∈F, Route G vs S d.1 d.2)
    (bound : ∀ x, count F (fun S => S x)≤cap x) :
    Send (Split G vs) (capacity b cap) b (pair d) := by
  refine ⟨F.map token,by simpa,?_,?_⟩
  · intro f i
    obtain ⟨S,m,rfl⟩ := List.mem_map.mp i
    exact forward (valid _ m)
  rintro ⟨x,f⟩ y
  rw [massOfMap]
  cases f with
  | false => simpa [token,capacity] using bound x
  | true =>
    apply Nat.le_trans sub.length_le
    exact Nat.le_of_eq len
end Join
end Bridge.Clean.Flow
