import OnlineChain
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}

theorem cannot (a : Clear G (x::y::l)) (m : z∈y::l)
    (c : Connect G x b) (p : Path (chain y l ++ G) b z w) : False := by
  induction p with
  | nil => exact a (.inl ⟨rfl,m⟩) c
  | step e _ ih =>
    rcases List.mem_append.mp e with k|k
    · exact a (.inl ⟨rfl,(both (points k)).1⟩) c
    exact ih m (c.join (direct k))

theorem peel (p : Path H a z w) (sub : H⊆(x,y)::G) :
    (∃ u, Path H a z u ∧ u⊆G) ∨ ((x,y)∈H ∧ ∃ u, Path H y z u ∧ u⊆G) := by
  induction p with
  | nil => exact .inl ⟨[],.nil _,by simp⟩
  | @step v b z w e _ ih =>
    rcases ih with ⟨u,k,m⟩|j
    · rcases List.mem_cons.mp (sub e) with eq|n
      · cases eq; exact .inr ⟨e,_,k,m⟩
      exact .inl ⟨_,.step e k,List.cons_subset.mpr ⟨n,m⟩⟩
    exact .inr j

theorem compel (a : Clear G (x::l)) (p : Path H x (last x l) w)
    (sub : w⊆chain x l ++ G) : chain x l ⊆ H := by
  induction l generalizing x w with
  | nil => simp [chain]
  | cons y l ih =>
    have r : Path w x (last y l) w := p.change (fun _ i => i)
    rcases peel (x:=x) (y:=y) (G:=chain y l ++ G) r sub with ⟨u,h,k⟩|⟨e,u,h,k⟩
    · exact (cannot a (arrives y l) (stay _ _) (h.change (fun _ m => k m))).elim
    exact List.cons_subset.mpr ⟨p.subset e,ih a.tail
      (h.change (fun _ m => p.subset (h.subset m))) k⟩

end Bridge.Clean.Distance.Online
