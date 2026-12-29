prelude
import Virtual38
namespace Event38
open LocalGraph JointCover PairLaw WalkMix Fabric

variable {U F : Type} [DecidableEq U] [DecidableEq F] {n W a T L c : Nat} {phys : F → U × U}
    {v : V n → U} {G : List F} {p : E n → List F} {f : State n}

structure Quality (phys : F → U × U) (v : V n → U) (G H : List F) (W a T L c : Nat) : Prop where
  sub : H ⊆ G
  simple : H.Nodup
  size : H.length ≤ n*W*L
  degree : ∀ x, floorLoad W a ≤ load phys H (v x)*c
  diameter : ∀ x y, Active phys v H x → Active phys v H y →
    AtMost phys H ((80*T+2)*L) (x,y)
  route : LocalGraph.Host phys v H (floorLoad W a) (80*T*L) (c*costLimit n (40*T) 64)

theorem degree (he : Mapped phys v G f L c p)
    (inj : ∀ x y, v x = v y → x = y) (x : V n) :
    load id (graph f) x ≤ load phys (union G f p) (v x)*c := by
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

omit [DecidableEq U] [DecidableEq F] in
theorem virtualHost (h : Ready W a T f) :
    LocalGraph.Host id id (graph f) (floorLoad W a) (80*T) (costLimit n (40*T) 64) := by
  intro A inst ends D nd bound
  rw [show 80*T = 40*T+40*T by omega]
  exact h.every A ends D nd fun t x => Nat.le_trans (bound t x) (h.low x)

omit [DecidableEq U] in
theorem routed (h : Ready W a T f) (he : Mapped phys v G f L c p) :
    LocalGraph.Host phys v (union G f p) (floorLoad W a) (80*T*L) (c*costLimit n (40*T) 64) := by
  intro A inst ends D nd bound
  obtain ⟨b,hb⟩ := virtualHost h A ends D nd bound
  exact ⟨_,WalkMix.transport he (ends := ends) hb⟩

omit [DecidableEq U] in
theorem link {k R J : Nat} (hk : 0 < k) (h : LocalGraph.Host phys v G k R J) (x y : V n) :
    AtMost phys G R (v x,v y) := by
  have small : Mixing.Demand (fun _ : Unit => (x,y)) [()] k := by
    intro t z
    simp only [mcons,mnil,Nat.add_zero,hit]
    cases t <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split <;> omega
  obtain ⟨p,hp⟩ := h Unit _ _ (by simp) small
  exact ⟨_,hp.1 () (by simp)⟩

omit [DecidableEq U] in
theorem extension (h : Ready W a T f) (he : Mapped phys v G f L c p)
    {x y : U} (hx : Active phys v (union G f p) x) (hy : Active phys v (union G f p) y) :
    AtMost phys (union G f p) ((80*T+2)*L) (x,y) := by
  obtain ⟨i,l,tl,hl,sl⟩ := access he hx
  obtain ⟨j,r,tr,hr,sr⟩ := access he hy
  obtain ⟨q,tq,hq,sq⟩ := link h.pos (routed h he) i j
  refine ⟨_,.join (.flip tl) (.join tq tr),?_,?_⟩
  · rw [List.length_append,List.length_append,Nat.add_mul];omega
  · intro e em
    rcases List.mem_append.mp em with a|b
    · exact sl _ a
    rcases List.mem_append.mp b with a|b
    · exact sq _ a
    · exact sr _ b

theorem output (h : Ready W a T f) (nd : G.Nodup)
    (inj : ∀ x y, v x = v y → x = y) (he : Mapped phys v G f L c p) :
    Quality phys v G (union G f p) W a T L c := by
  refine ⟨List.filter_sublist.subset,nd.filter _,?_,fun x => Nat.le_trans (h.low x)
    (degree he inj x),fun _ _ => extension h he,routed h he⟩
  have hs : union G f p ⊆ (graph f).flatMap p :=
    fun _ hy => of_decide_eq_true (List.mem_filter.mp hy).2
  have hu : (union G f p).Nodup := nd.filter _
  have hz := supply_bound (vs := vs n) (virt := id) (links := graph f) (W := W) mem h.high
  rw [LocalGraph.size] at hz
  exact Nat.le_trans (hu.length_le_of_subset hs)
    (Nat.le_trans (length_budget fun a ha => (he.1 a ha).2.1) (Nat.mul_le_mul_right _ hz))
end Event38
