import OnlineSort
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}

theorem sortedRow (d : Data E s ps vs) (a : vs≠[]) (r : P) :
    ∃ x l, x::l⊆vs ∧ mass s Prod.fst r ≤ l.length+1 ∧
      ∀ ⦃y z⦄, Front (x::l) y z → E r y z := by
  let b := select s (fun z => z.1=r)
  let t := b.map Prod.snd
  have nd : t.Nodup := mapDistinct (sub.nodup d.nd)
    (fun _ i _ j eq => Prod.ext ((sel.mp i).2.trans (sel.mp j).2.symm) eq)
  have f : ∀ y∈t,inc s r y := by
    intro y m
    obtain ⟨⟨q,z⟩,i,rfl⟩ := List.mem_map.mp m
    have j := (sel.mp i).2
    change q=r at j
    subst q;exact (sel.mp i).1
  obtain ⟨l,h,o⟩ := ascending t (ix E s r) nd
    (fun x i y j => Link.same d (f x i) (f y j))
  have e : l.length=mass s Prod.fst r := h.length_eq.trans (List.length_map _)
  have hit := fun y (m : y∈l) => f y (h.mem_iff.mp m)
  cases l with
  | nil =>
    cases vs with
    | nil => contradiction
    | cons x v =>
      refine ⟨x,[],by simp,by simp at e;omega,?_⟩
      simp [Front]
  | cons x l =>
    refine ⟨x,l,fun {y} m => d.col _ (hit y m),Nat.le_of_eq e.symm,?_⟩
    intro y z k
    have lt := headOrder o k
    have c := d.compareIx (hit y (both k).1) (hit z (both k).2) (Nat.le_of_lt lt)
    exact c.resolve_left (fun eq => by subst z;exact Nat.lt_irrefl _ lt)

def SeenBy (G : List (V × V)) (E : Edge P V) (A : P → P → Prop) (r : P) :=
  ∀ e∈G, ∃ q, A q r ∧ E q e.1 e.2

theorem bypass (a : SeenBy G E A r) (h : Connect G x y) : Prior E A r x y := by
  obtain ⟨w,p⟩ := h
  suffices ∀ b, Prior E A r b x → Prior E A r b y from this x .same
  induction p with
  | nil => exact fun _ u => u
  | step e _ ih =>
    obtain ⟨_,j,k⟩ := a _ e
    exact fun b u => ih b (.step u j k)

end Bridge.Clean.Distance.Online
