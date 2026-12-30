import BranchHeight
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Iter
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}
variable {l : List P} {n m N B : Nat}

theorem clean (f : t ∈ low F ps x 1) (g : r ∈ low F ps x 1) : ¬bad F x t r := by
  intro z
  have h := (lowInfo f).2.2.1
  have more := List.length_pos_of_mem (show r ∈ select ps (bad F x t) from
    sel.mpr ⟨(lowInfo g).1,z⟩)
  unfold count at h; omega

theorem stepAt (o : Strict A) (mq : q ∈ low F ps x 1) (mt : t ∈ low F ps x 1)
    (mc : c ∈ low F ps x 1) (mr : r ∈ low F ps x 1)
    (qt : A q t) (tc : A t c) (cr : A c r) : exitAt F x q t r := by
  have hq := (lowInfo mq).2.1
  have ht := (lowInfo mt).2.1
  exact ⟨bridgeGood o qt (o.trans _ _ _ tc cr) hq ht (lowInfo mr).2.1
    (clean mq mr) (clean mt mr),c,bridgeGood o qt tc hq ht (lowInfo mc).2.1
    (clean mq mc) (clean mt mc),cr⟩

variable {L : Law E A s k} {D : Data E s ps vs} (p : Params L D F B m)
include p

theorem flat (mq : q ∈ low F ps x 1) (fit : l ⊆ low F ps x 1) (ord : l.Pairwise A)
    (after : ∀ t ∈ l, A q t)
    (free : ∀ t ∈ l, ¬ paid F ps vs B m x q t)
    (same : ∀ t ∈ l, ht F ps vs B m q t = n) : l.length ≤ 2 := by
  match l with
  | [] | [_] | [_,_] => simp
  | t::c::r::l =>
    have mt : t ∈ t::c::r::l := by simp
    have mr : r ∈ t::c::r::l := by simp
    have s := List.pairwise_cons.mp ord
    have e := stepAt L.ord mq (fit mt) (fit (show c ∈ t::c::r::l by simp)) (fit mr)
      (after t mt) (s.1 c (by simp)) ((List.pairwise_cons.mp s.2).1 r (by simp))
    exact False.elim (free _ mt (mustPay p (lowInfo (fit mt)).1 (lowInfo (fit mr)).1 e
      ((same _ mt).trans (same _ mr).symm)))

theorem pivot (mq : q ∈ low F ps x 1) (fit : l ⊆ low F ps x 1) (ord : l.Pairwise A)
    (nd : l.Nodup) (after : ∀ t ∈ l, A q t) :
    l.length ≤ 2*m + total ps (fun t => flag (paid F ps vs B m x q t)) := by
  let C := paid F ps vs B m x q
  let u := select l (fun t => ¬ C t)
  have z : u.length ≤ (List.range m).length*2 := by
    apply capacity u (ht F ps vs B m q) (List.range m) 2
    · intro t mt
      have a := (sel.mp mt).1
      exact List.mem_range.mpr (heightSpec p (lowInfo (fit a)).1 (after _ a)).1
    intro n _
    let w := select u (fun t => ht F ps vs B m q t = n)
    have sl : w.Sublist l := sub.trans sub
    apply flat p mq (List.Subset.trans sl.subset fit) (ord.sublist sl)
      (fun _ g => after _ (sl.subset g)) _ (n := n)
    · exact fun _ g => (sel.mp g).2
    exact fun _ g => (sel.mp (sel.mp g).1).2
  have le := sumSub nd (show l ⊆ ps from fun _ g => (lowInfo (fit g)).1) (fun t => flag (C t))
  rw [flags] at le
  rw [List.length_range] at z
  have a : count l C+u.length=l.length := part l C
  change _ ≤ 2*m + total ps (fun t => flag (C t))
  omega

end Bridge.Clean.Time.Nest.Scale.Iter
