import Weights
set_option autoImplicit false
namespace Bridge.Clean.Time.Trace
open Dye
variable {X Y P : Type} {s : List X}
variable {V : Type} {A : P → P → Prop} {k d : Nat}
  {t : List (Tile P V)} {ps : List P}

abbrev Node (P : Type) := Bool × Key P
def domain (ps : List P) : List (Node P) :=
  (square ps).map (Prod.mk false) ++ (square ps).map (Prod.mk true)
def ends (t : List (Tile P V)) : List (Node P) :=
  t.map (fun i => (false,i.l)) ++ t.map (fun i => (true,i.r))

def link (t : List (Tile P V)) (x y : Node P) :=
  ∃ i ∈ t, (x=(false,i.l) ∧ y=(true,i.r)) ∨ (x=(true,i.r) ∧ y=(false,i.l))

variable {x y z : Node P}

theorem link.rev (m : link t x y) : link t y x := by
  obtain ⟨i,n,a|a⟩ := m
  · exact ⟨i,n,.inr a.symm⟩
  exact ⟨i,n,.inl a.symm⟩

theorem link.active (m : link t x y) : x ∈ ends t := by
  obtain ⟨i,n,⟨rfl,_⟩|⟨rfl,_⟩⟩ := m
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,n,rfl⟩))
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,n,rfl⟩))

theorem domainND (nd : ps.Nodup) : (domain ps).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨mapDistinct (sqND nd) (fun _ _ _ _ e => (Prod.mk.inj e).2),
    mapDistinct (sqND nd) (fun _ _ _ _ e => (Prod.mk.inj e).2),?_⟩
  intro a m b n e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp n
  exact Bool.noConfusion (Prod.mk.inj e).1

theorem subsetEnds (net : Network ps t A k) : ends t ⊆ domain ps := by
  intro z m
  rcases List.mem_append.mp m with l|l
  · obtain ⟨i,n,rfl⟩ := List.mem_map.mp l
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,(net.fits _ n).1,rfl⟩))
  obtain ⟨i,n,rfl⟩ := List.mem_map.mp l
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,(net.fits _ n).2,rfl⟩))

theorem degreeL (t : List (Tile P V)) (q : Key P) :
    deg (ends t) (false,q) = mass t Tile.l q := by
  unfold deg ends mass
  rw [← flags,← flags]
  unfold total
  simp [Function.comp_def,flag]
  simp [List.map_const',List.sum_replicate_nat,Prod.mk.injEq]
  apply congrArg List.sum; apply List.map_congr_left; intro i _; split <;> split <;> grind

theorem degreeR (t : List (Tile P V)) (q : Key P) :
    deg (ends t) (true,q) = mass t Tile.r q := by
  unfold deg ends mass
  rw [← flags,← flags]
  unfold total
  simp [Function.comp_def,flag]
  simp [List.map_const',List.sum_replicate_nat,Prod.mk.injEq]
  apply congrArg List.sum; apply List.map_congr_left; intro i _; split <;> split <;> grind

theorem minDegree (minD : ∀ i ∈ t, d ≤ mass t Tile.l i.l ∧ d ≤ mass t Tile.r i.r)
    (m : x ∈ ends t) : d ≤ deg (ends t) x := by
  rcases List.mem_append.mp m with l|l
  · obtain ⟨i,n,rfl⟩ := List.mem_map.mp l
    rw [degreeL]; exact (minD _ n).1
  obtain ⟨i,n,rfl⟩ := List.mem_map.mp l
  rw [degreeR]; exact (minD _ n).2

theorem imageCount {l : List X} {u : List Y} {f : X → Y} {g : Y → Prop}
    (n : l.Nodup) (m : u.Nodup)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x=f y → x=y)
    (all : ∀ x ∈ l, f x ∈ u ∧ g (f x))
    (cover : ∀ y, g y → ∃ x ∈ l, f x=y) : count u g = l.length := by
  apply Nat.le_antisymm
  · rw [← List.length_map (as:=l) f]
    apply (sub.nodup m).length_le_of_subset
    intro y h
    exact List.mem_map.mpr (cover _ (sel.mp h).2)
  exact cardMap (f := f) n _ (fun _ h => sel.mpr (all _ h)) inj

theorem degreeEq (net : Network ps t A k) (nd : ps.Nodup) (x : Node P) :
    count (domain ps) (link t x) = deg (ends t) x := by
  obtain ⟨side,q⟩ := x
  cases side with
  | false =>
    rw [degreeL]
    apply imageCount (f := fun i => (true,i.r)) (sub.nodup net.nd) (domainND nd)
    · intro i m j n e
      exact net.simple _ (sel.mp m).1 _ (sel.mp n).1 ((sel.mp m).2.trans (sel.mp n).2.symm)
        (Prod.mk.inj e).2
    · intro i m
      obtain ⟨mi,eq⟩ := sel.mp m
      have h : link t (false,q) (true,i.r) := ⟨i,mi,.inl ⟨congrArg _ eq.symm,rfl⟩⟩
      exact ⟨subsetEnds net h.rev.active,h⟩
    rintro y ⟨i,m,⟨e,rfl⟩|⟨e,_⟩⟩
    · exact ⟨_,sel.mpr ⟨m,(Prod.mk.inj e).2.symm⟩,rfl⟩
    exact Bool.noConfusion (Prod.mk.inj e).1
  | true =>
    rw [degreeR]
    apply imageCount (f := fun i => (false,i.l)) (sub.nodup net.nd) (domainND nd)
    · intro i m j n e
      exact net.simple _ (sel.mp m).1 _ (sel.mp n).1 (Prod.mk.inj e).2
        ((sel.mp m).2.trans (sel.mp n).2.symm)
    · intro i m
      obtain ⟨mi,eq⟩ := sel.mp m
      have h : link t (true,q) (false,i.l) := ⟨i,mi,.inr ⟨congrArg _ eq.symm,rfl⟩⟩
      exact ⟨subsetEnds net h.rev.active,h⟩
    rintro y ⟨i,m,⟨e,_⟩|⟨e,rfl⟩⟩
    · exact Bool.noConfusion (Prod.mk.inj e).1
    exact ⟨_,sel.mpr ⟨m,(Prod.mk.inj e).2.symm⟩,rfl⟩
end Bridge.Clean.Time.Trace
