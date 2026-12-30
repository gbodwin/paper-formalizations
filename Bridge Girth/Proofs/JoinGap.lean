import JoinFlow
set_option autoImplicit false
namespace Bridge.Clean.Flow
open scoped Classical
open Offline Offline.Three Offline.Forest Offline.Forest.Vertex Matching
variable {V : Type} {G Y : V → V → Prop} {d : V × V} {b n p k N T K : Nat}
    {s : List Row} {D : Pad} {v : List (V × V)}

namespace Join
open Sampling
variable {vs pay : List V} {D' : List (V × V)} {cap : V → Nat}
theorem claim66 (nd : D'.Nodup) (size : vs.length=n) (num : D'.length=p)
    (ends : ∀ x y, G x y → x∈vs ∧ y∈vs)
    (pairs : ∀ d∈D', d.1∈vs ∧ d.2∈vs)
    (frac : ∀ d∈D', ∃ F : List (V → Prop), F.length=b ∧
      (∀ S∈F, Route G vs S d.1 d.2) ∧ ∀ x, count F (fun S => S x)≤cap x)
    (low : ∀ S, (∀ d∈D', Route G vs S d.1 d.2) → k≤count pay S) :
    ∃ (us : List (V × Bool)) (ds ps : List ((V × Bool) × (V × Bool)))
      (c : V × Bool → V × Bool → Nat), us.length=2*n ∧
    (∀ x y, Split G vs x y → x∈us ∧ y∈us) ∧
    ds.Nodup ∧ ds.length=p ∧ (∀ d∈ds, d.1∈us ∧ d.2∈us) ∧
    price ps c=Dye.total pay cap ∧ (∀ d∈ds, Send (Split G vs) c b d) ∧
    ∀ Y, Buys (Split G vs) Y ds → k≤cost ps Y := by
  let us := table vs (fun _ => [false,true])
  have here : ∀ v∈vs, ∀ i : Bool, (v,i)∈us :=
    fun _ m i => member.mpr ⟨m,by cases i <;> simp⟩
  refine ⟨us,D'.map pair,pay.map join,capacity b cap,?_,?_,mapDistinct nd ?_,
    by simpa,?_,?_,?_,?_⟩
  · simp [us,Sampling.size,Dye.const,size,Nat.mul_comm]
  · intro x y e
    cases e with
    | pay m => exact ⟨here _ m _,here _ m _⟩
    | move i => exact ⟨here _ (ends _ _ i).1 _,here _ (ends _ _ i).2 _⟩
  · exact fun _ _ _ _ e => Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1
      (Prod.mk.inj (Prod.mk.inj e).2).1
  · intro d i
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp i
    exact ⟨here _ (pairs _ m).1 _,here _ (pairs _ m).2 _⟩
  · simp [price,Dye.total,capacity,join,Function.comp_def]
  · intro d i
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp i
    obtain ⟨_,len,z,t⟩ := frac _ m
    exact routeFlow len z t
  intro Y h
  rw [cost,massOfMap]
  apply low
  intro d i
  obtain ⟨_,w⟩ := h _ (List.mem_map.mpr ⟨d,i,rfl⟩)
  exact back w
end Join
end Bridge.Clean.Flow
