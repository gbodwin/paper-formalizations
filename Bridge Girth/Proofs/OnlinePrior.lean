import OnlineAppend
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}

theorem nextData (d : Data J S (List.range i) vs) (h : Clear B l) (f : l⊆vs) :
    Data (next J i l) (extend S i l) (List.range (i+1)) vs := by
  refine ⟨nextSystem d h,List.nodup_append.mpr ⟨mapDistinct h.nodup ?_,d.nd,?_⟩,
    List.nodup_range,d.vertices,?_,?_⟩
  · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  · intro e m w n eq
    subst w
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact Nat.lt_irrefl _ (below d n)
  · rintro ⟨j,x⟩ m
    apply List.mem_range.mpr
    rcases member.mp m with ⟨rfl,_⟩|a
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (below d a)
  · rintro ⟨j,x⟩ m
    rcases member.mp m with ⟨_,b⟩|a
    · exact f b
    exact d.col _ a

def Paid (B : List (V × V)) (J : Edge Nat V) :=
  ∀ ⦃j x y⦄, J j x y → Connect B x y

theorem reduce (b : j≤i) (p : Prior (next J i l) earlier j x y) : Prior J earlier j x y := by
  induction p with
  | same => exact .same
  | step _ k e ih =>
    exact .step ih k (e.resolve_left (fun a => (Nat.ne_of_lt (Nat.lt_of_lt_of_le k b)) a.1))

theorem previous (a : Paid B J) (p : Prior J earlier j x y) : Connect B x y := by
  induction p with
  | same => exact stay _ _
  | step _ _ e ih => exact ih.join (a e)

theorem nextSep (d : Data J S (List.range i) vs) (a : Paid B J)
    (h : Clear B l) (t : Separated J earlier) : Separated (next J i l) earlier := by
  rintro j x y (⟨rfl,e⟩|e) p
  · exact h e (previous a (reduce (Nat.le_refl _) p))
  exact t e (reduce (Nat.le_of_lt (below d (d.sys.support e).1)) p)

theorem sepFree (f : Separated E A) : Free E A k := by
  intro r m v e _ h
  have a : ∀ i, i≤m → Prior E A r (v 0) (v i) := by
    intro i
    induction i with
    | zero => exact fun _ => .same
    | succ i ih =>
      intro l
      exact .step (ih (by omega)) (h.prior i l) (h.step i l)
  exact f h.river (a _ (Nat.le_refl _))

end Bridge.Clean.Distance.Online
