import NetworkWalk
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}

def reaches (G : Node P V W → Node P V W → Prop) (C : List (Link P V W)) (r : P) :=
  ∃ k b, Walk (after G C) (.src r) (.dst r) k b

theorem encode (d : Data E s ps vs)
    (h : Connected s E color L t (Cut.join f (erase C)) r) :
    reaches (Arc s E color L t f) C r := by
  obtain ⟨m,v,z,R,ok⟩ := h
  have p := R.pos
  let G := after (Arc s E color L t f) C
  have clear : ∀ i, i<m → ∀ e, tag e=some (v i,z i) → e∉C := by
    intro i h e eq m
    exact ok i h (.inr (List.mem_map.mpr ⟨e,m,eq⟩))
  have suf : ∀ j i, i+j=m-1 → ∃ k b, Walk G (.inp (z i) (v i)) (.dst r) k b := by
    intro j
    induction j with
    | zero =>
      intro i e
      rw [show i=m-1 by omega]
      have hi : m-1<m := by omega
      exact ⟨_,_,.step ⟨.gate ⟨_,R.last.1⟩ ⟨_,_,R.last.2⟩ (fun a => ok _ hi (.inl a)),
        clear _ hi _ rfl⟩ (.step ⟨.exit R.last.1 R.last.2,clear _ hi _ rfl⟩ (.nil _))⟩
    | succ j ih =>
      intro i e
      obtain ⟨k,b,w⟩ := ih (i+1) (by omega)
      obtain ⟨q,u,a,l,b',c⟩ := R.next i (by omega)
      have hi : i<m := by omega
      exact ⟨_,_,.step ⟨.gate ⟨_,(d.sys.support a).1⟩ ⟨_,_,b'⟩ (fun a => ok _ hi (.inl a)),
        clear _ hi _ rfl⟩ (.step ⟨.step a l b' c,clear _ hi _ rfl⟩ w)⟩
  obtain ⟨_,_,w⟩ := suf (m-1) 0 (by omega)
  exact ⟨_,_,.step ⟨.enter R.first.1 R.first.2,clear _ p _ rfl⟩ w⟩

theorem original {G : Node P V W → Node P V W → Prop}
    (w : Walk (after G C) a u k b) : Walk G a u k b := by
  induction w with
  | nil => exact .nil _
  | step e _ ih => exact .step e.1 ih

theorem intact (d : Data E s ps vs) : reaches (Arc s E color L t f) [] r ↔
    Connected s E color L t f r := by
  constructor
  · rintro ⟨_,_,w⟩
    obtain ⟨v,z,a,b⟩ := decode (original w)
    exact ⟨_,v,z,a,b⟩
  rintro ⟨m,v,z,a,b⟩
  apply encode d
  refine ⟨m,v,z,a,fun i h => ?_⟩
  simp [Cut.join,erase,b i h]
end Bridge.Clean.Network
