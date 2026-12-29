prelude
import ThreeHop
namespace WalkMix
open LocalGraph JointCover Fabric Mixing
variable {U F A : Type} [DecidableEq F] [DecidableEq U] {n d W L C t Q : Nat}
  {f : State n} {G : List F} {phys : F → U × U} {v : V n → U}
  {p : E n → List F}


theorem fits (r : Regular f d W) : Fits f W :=
  fun x => by rw [valence]; exact r.high _

theorem edges (r : Regular f d W) : (graph f).length ≤ n*W := by
  have h := supply_bound (vs := vs n) (virt := id) (links := graph f) (W := W) mem (fits r)
  rwa [LocalGraph.size] at h

omit [DecidableEq U] in
theorem union_size (nd : G.Nodup) (he : Mapped phys v G f L C p) (h : Regular f d W) :
    (union G f p).length ≤ n*W*L := by
  have hs : union G f p ⊆ (graph f).flatMap p :=
    fun _ hy => of_decide_eq_true (List.mem_filter.mp hy).2
  have hu : (union G f p).Nodup := nd.filter _
  exact Nat.le_trans (hu.length_le_of_subset hs)
    (Nat.le_trans (length_budget fun a ha => (he.1 a ha).2.1) (Nat.mul_le_mul_right _ (edges h)))

theorem minimum (he : Mapped phys v G f L C p) (h : Regular f d W)
    (inj : ∀ x y, v x = v y → x = y) (x : V n) :
    d ≤ load phys (union G f p) (v x)*C := by
  have hdeg : d ≤ load id (graph f) x := by rw [valence]; exact h.low _
  apply Nat.le_trans hdeg
  apply Nat.le_trans _ (charge (fun _ ha => support he ha) he.2 (incident phys (v x)))
  rw [load,mjoin]
  apply mono
  rintro ⟨a,c⟩ ha
  have ne : a ≠ c := by intro h; subst c; exact Nat.lt_irrefl _ (edge_order ha).1
  have hv : v a ≠ v c := fun eq => ne (inj _ _ eq)
  let side := fun u => decide (u = v x)
  unfold incident
  split
  next hx =>
    have hd : side (v a) ≠ side (v c) := by
      change a = x ∨ c = x at hx
      rcases hx with rfl|rfl <;> simp [side,hv,Ne.symm hv]
    have ht : Trail phys (v a) (v c) (p (a,c)) := (he.1 _ ha).1
    obtain ⟨e,hem,hcross⟩ := crosses_trail ht hd
    apply Nat.le_trans _ (summand hem (incident phys (v x)))
    have hi : (phys e).1 = v x ∨ (phys e).2 = v x := by
      by_cases hh : (phys e).1 = v x
      · exact .inl hh
      by_cases hy : (phys e).2 = v x
      · exact .inr hy
      simp [side,crosses,hh,hy] at hcross
    simp [incident,hi]
  next => exact Nat.zero_le _

omit [DecidableEq U] in
theorem transport {R J : Nat} (he : Mapped phys v G f L C p) {A : Type} {ends : A → V n × V n}
    {D : List A} {r : A → List (E n)} (hr : Embeds ends id D (graph f) R J r) :
    Embeds (Pad.via v ends) phys D (union G f p) (R*L) (C*J)
      (fun a => (r a).flatMap p) := by
  constructor
  · intro a ha
    obtain ⟨ht,hl,hs⟩ := hr.1 a ha
    have hc : Connects (Pad.via v id) (graph f) R (Pad.via v ends a) (r a) :=
      ⟨Pad.push_walk v ht,hl,hs⟩
    obtain ⟨ht',hl',hs'⟩ := lift_connects he hc
    exact ⟨ht',hl',fun _ hm => support he (hs' _ hm)⟩
  · intro e
    have hs : ∀ u ∈ D.flatMap r, u ∈ graph f := by
      intro u hu
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hu
      exact (hr.1 _ ha).2.2 _ hm
    have hc := he.2 e
    rw [mjoin] at hc
    rw [← List.flatMap_assoc,mjoin]
    exact Nat.le_trans (charge hs hr.2 _) (Nat.mul_le_mul_right _ hc)

omit [DecidableEq U] in
theorem diameter {B : Nat} (he : Mapped phys v G f L C p) (h : Enough f B t Q)
    (hk : 0 < B) {x y : U} (hx : Active phys v (union G f p) x)
    (hy : Active phys v (union G f p) y) : AtMost phys (union G f p) ((t+2)*L) (x,y) := by
  obtain ⟨a,l,tl,hl,sl⟩ := access he hx
  obtain ⟨c,r,tr,hr,sr⟩ := access he hy
  let i : Ticket n (B^t) := (c,⟨0,Nat.pow_pos hk⟩)
  obtain ⟨ht,hw,hs⟩ := routes h a i
  have hc : Connects (Pad.via v id) (graph f) t (v a,v c) (leg h a i) :=
    ⟨Pad.push_walk v ht,hw,hs⟩
  obtain ⟨tm,hm,sm⟩ := lift_connects he hc
  refine ⟨_,.join (.flip tl) (.join tm tr),?_,?_⟩
  · rw [List.length_append,List.length_append,Nat.add_mul]; omega
  · intro e em
    rcases List.mem_append.mp em with hm|hm
    · exact sl _ hm
    rcases List.mem_append.mp hm with hm|hm
    · exact support he (sm _ hm)
    · exact sr _ hm

structure Quality (phys : F → U × U) (v : V n → U) (G H : List F)
    (W L C t Q : Nat) : Prop where
  sub : H ⊆ G
  simple : H.Nodup
  size : H.length ≤ n*W*L
  degree : ∀ x, W ≤ 16*(load phys H (v x)*C)
  diameter : ∀ x y, Active phys v H x → Active phys v H y → AtMost phys H ((t+2)*L) (x,y)
  route : Host phys v H W ((t+t)*L) (C*costLimit n t Q)

theorem quality {B : Nat} (hn : 0 < n) (h : Regular f d W) (s : Scale f B) (a : Enough f B t Q)
    (nd : G.Nodup) (inj : ∀ x y, v x = v y → x = y)
    (he : Mapped phys v G f L C p) :
    Quality phys v G (union G f p) W L C t Q := by
  refine ⟨List.filter_sublist.subset,nd.filter _,union_size nd he h,?_,
    fun _ _ => diameter he a s.pos,?_⟩
  · intro x
    apply Nat.le_trans _ (Nat.mul_le_mul_left 16 (minimum he h inj x))
    exact h.ratio
  · intro A _ ends D hnd hd
    obtain ⟨r,hr⟩ := universal hn h s a A ends D hnd hd
    exact ⟨_,transport he hr⟩

omit [DecidableEq U] in
theorem embed (host : Host phys v G W L C) (h : Fits f W) :
    ∃ p, Mapped phys v G f L C p := by
  apply host _ id _ (simple f)
  intro t x
  apply Nat.le_trans _ (h x)
  apply mono
  intro a _
  cases t <;> simp [hit,incident] <;> split <;> simp_all

omit [DecidableEq U] in
theorem possible (host : Host phys v G W L C) :
    ∃ out, Algorithm phys v G W L C out := by
  classical
  have h (f : State n) : ∃ p, Fits f W → Mapped phys v G f L C p := by
    by_cases hp : Fits f W
    · obtain ⟨p,h⟩ := embed host hp
      exact ⟨p,fun _ => h⟩
    · exact ⟨fun _ => [],fun t => False.elim (hp t)⟩
  exact ⟨fun f => union G f (Classical.choose (h f)),fun f hf =>
    ⟨_,Classical.choose_spec (h f) hf,rfl⟩⟩

end WalkMix
