import OnlineLift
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
variable {M U W : Arcs} {a₀ b₀ : Nat}
variable {N : Link.Naming vs} {c : Scale R} {C L h width : Nat}

theorem transport (d : Data E s ps vs) (N : Link.Naming vs)
    (sep : Separated E A) : Separated (rename N E) A := by
  have lift : ∀ {r i j}, rename N E r i j → E r (N.read i) (N.read j) := by
    rintro r i j ⟨x,y,e,rfl,rfl⟩
    rw [N.undo x (d.col _ (d.sys.support e).1),N.undo y (d.col _ (d.sys.support e).2)]
    exact e
  intro r i j e u
  apply sep (lift e)
  clear e
  induction u with
  | same => exact .same
  | step _ a b ih => exact .step ih a (lift b)

structure Estimate (n p k : Nat) : Prop where
  spine : n≤k+1
  half : p≤2*k
  sep : ∀ {P V : Type} {E : Edge P V} {A : P → P → Prop} {s : Rows P V}
    {ps : List P} {vs : List V}, Data E s ps vs → Strict A → Separated E A →
    vs.length=n → ps.length≤p → s.length≤k+ps.length

theorem estimate (h : Win (List.range n) k p [] []) (hn : 2≤n)
    (hp : 1≤p) (fit : p≤n*n) : Estimate n p (2*k) := by
  have z := spine List.nodup_range hp h
  rw [List.length_range] at z
  have b := pairs h hn fit
  refine ⟨by omega,by omega,?_⟩
  intro P V E A s ps vs d o sep eq u
  obtain ⟨N⟩ := Link.naming (vs:=vs) (by omega)
  subst n
  have a : List.range vs.length ≠ [] := by intro bad;have j := congrArg List.length bad;rw [List.length_range,List.length_nil] at j;omega
  have t := truncate a (by simp [Within]) List.nodup_nil List.nodup_nil h u
  have g := (exactGame List.nodup_range a).mp t (image d N) o (transport d N sep) rfl
  rw [List.length_map] at g
  omega

end Bridge.Clean.Distance.Online
