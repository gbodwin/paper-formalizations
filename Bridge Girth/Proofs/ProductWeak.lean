import ProductPaths
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}
open Hop Hop.Core Distance Distance.Online
variable {d n J T q m v B l : Nat}
variable {G : Node P V W → Node P V W → Prop} {ds : List P}
    {paid path : List (Link P V W)} {N price K : Nat}
variable {F : Stream P V W}

theorem weak (g : Gap G ds T N t price) (h : Sends G ds F b) :
    F.length*t ≤ N*b := by
  obtain ⟨_,paid,_,hi,endp,_⟩ := g.finite
  have charge : ∀ e : Link P V W, G e.1 e.2 → charged e → e∈paid :=
    fun e w => (endp _ _ w).2.2
  rw [← Dye.const]
  have le : total F (fun _ => t) ≤ total F (fun i => total paid (fun e => flag (e∈i.2))) := by
    apply Dye.mon
    intro i m
    obtain ⟨p,r,l⟩ := h.uses _ m
    exact pays g p r l charge
  rw [Dye.swap F paid (fun i e => flag (e∈i.2))] at le
  apply Nat.le_trans le
  apply Nat.le_trans _ (Nat.mul_le_mul_right b hi)
  rw [← Dye.const]
  exact Dye.mon (fun e _ => by rw [flags];exact h.load e)

def Level (ds : List P) (F : Stream P V W) (k : Nat) :=
  ∀ r∈ds, k≤count F (fun i => i.1=r)

theorem totalFlow (g : Gap G ds T N t price) (h : Sends G ds F b) (z : Level ds F k) :
    ds.length*k ≤ F.length := by
  have a : total ds (fun _ => k) ≤ total ds (fun r => total F (fun i => flag (i.1=r))) := by
    exact Dye.mon (fun r i => by rw [flags];exact z r i)
  rw [Dye.const,Dye.swap ds F (fun r i => flag (i.1=r))] at a
  have e : total F (fun i => total ds (fun r => flag (i.1=r)))=total F (fun _ => 1) := by
    apply Dye.eq
    intro i m
    have u := onlyOne (h.uses _ m).1 g.unique (fun _ => 1)
    simpa [eq_comm] using u
  rwa [e,Dye.const,Nat.mul_one] at a

theorem simultaneous (g : Gap G ds T N t price) (h : Sends G ds F b) (z : Level ds F k) :
    ds.length*t*k≤N*b := by
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right t (totalFlow g h z)) (weak g h)
end Bridge.Clean.Network
