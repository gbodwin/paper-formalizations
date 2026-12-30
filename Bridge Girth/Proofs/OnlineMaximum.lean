import OnlineExact
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}
open Dye
variable {rs : List P}

theorem idle (h : Book vs i []) (a : x∈vs) : Book vs (i+1) [] := by
  have off : Offer vs [] [] x x :=
    ⟨List.Subset.refl _,List.nodup_nil,by simp [Within],a,a,stay _ _⟩
  exact h.record off ⟨List.Subset.refl _,List.Subset.refl _,List.nodup_nil,stay _ _⟩
    (fun _ b _ _ => b)

theorem optimum (d : vs.Nodup) (a : vs≠[]) (v : RP vs p k) :
    Attains vs p (k+p) ∧ Bound vs p k := by
  have g : Bound vs p k := (exactGame d a).mp v.1
  refine ⟨?_,g⟩
  by_cases h : k=0
  · subst k
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil vs a
    have q : ∀ i, Book vs i [] := by
      intro i
      induction i with
      | zero => exact blank d
      | succ i ih => exact idle ih m
    exact attain (q p)
  apply Classical.byContradiction
  intro nope
  have z : Win vs (k-1) p [] [] := by
    apply stepMax (blank d) (List.Subset.refl _)
    rw [Nat.zero_add]
    intro F b
    have le := b.limit g
    have ne : F.length≠k := fun eq => nope (eq ▸ attain b)
    omega
  have := v.2 _ z
  omega

theorem tailRounds (a : vs≠[]) (u : Within G vs) (nd : G.Nodup)
    (b : B.Nodup) (h : Win vs k p G B) : B.length≤k := by
  induction p generalizing B with
  | zero => exact h
  | succ p ih =>
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil vs a
    obtain ⟨H,r,c⟩ := h G x x ⟨List.Subset.refl _,nd,u,m,m,stay _ _⟩
    apply Nat.le_trans _ (ih r.nd c)
    exact List.Nodup.length_le_of_subset b r.keep

end Bridge.Clean.Distance.Online
