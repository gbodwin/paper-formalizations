prelude
import GoodSample
namespace LocalGraph
open JointCover Fabric Mixing
variable {U F A : Type} [DecidableEq F] [DecidableEq U] {n b k L C : Nat}
  {f : State n} {G : List F} {phys : F → U × U} {v : V n → U}
  {p : E n → List F}

def union (G : List F) (f : State n) (p : E n → List F) :=
  G.filter fun e => decide (e ∈ (graph f).flatMap p)

abbrev Mapped (phys : F → U × U) (v : V n → U) (G : List F) (f : State n)
    (L C : Nat) (p : E n → List F) :=
  Embeds (Pad.via v id) phys (graph f) G L C p

omit [DecidableEq U] in
theorem support (he : Mapped phys v G f L C p) :
    (graph f).flatMap p ⊆ union G f p := by
  intro e h
  refine List.mem_filter.mpr ⟨?_,decide_eq_true h⟩
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp h
  exact (he.1 a ha).2.2 e hp

omit [DecidableEq U] in
theorem union_size (nd : G.Nodup) (he : Mapped phys v G f L C p) (h : Rich f b k) :
    (union G f p).length ≤ n*width b k*L := by
  have hs : union G f p ⊆ (graph f).flatMap p :=
    fun _ hy => of_decide_eq_true (List.mem_filter.mp hy).2
  have hu : (union G f p).Nodup := nd.filter _
  exact Nat.le_trans (hu.length_le_of_subset hs)
    (Nat.le_trans (length_budget fun a ha => (he.1 a ha).2.1) (Nat.mul_le_mul_right _ (edges h)))

theorem minimum (he : Mapped phys v G f L C p) (h : Rich f b k)
    (inj : ∀ x y, v x = v y → x = y) (x : V n) :
    b*k ≤ load phys (union G f p) (v x)*C := by
  have hdeg : b*k ≤ load id (graph f) x := by rw [valence]; exact h.many _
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
theorem transport (he : Mapped phys v G f L C p) {A : Type} {ends : A → V n × V n}
    {D : List A} {r : A → List (E n)} (hr : Embeds ends id D (graph f) 4 (congestion n) r) :
    Embeds (Pad.via v ends) phys D (union G f p) (4*L) (C*congestion n)
      (fun a => (r a).flatMap p) := by
  constructor
  · intro a ha
    obtain ⟨ht,hl,hs⟩ := hr.1 a ha
    have hc : Connects (Pad.via v id) (graph f) 4 (Pad.via v ends a) (r a) :=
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

def Active (phys : F → U × U) (v : V n → U) (H : List F) (z : U) :=
  (∃ x, v x = z) ∨ ∃ e ∈ H, (phys e).1 = z ∨ (phys e).2 = z

omit [DecidableEq U] in
theorem access (he : Mapped phys v G f L C p) {z : U}
    (hz : Active phys v (union G f p) z) : ∃ x, AtMost phys (union G f p) L (v x,z) := by
  rcases hz with ⟨x,rfl⟩|⟨e,hm,hz⟩
  · exact ⟨x,[],.stay _,Nat.zero_le _,by simp⟩
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp (of_decide_eq_true (List.mem_filter.mp hm).2 :
    e ∈ (graph f).flatMap p)
  obtain ⟨l,hl,ht⟩ := (Rounding.access (he.1 a ha).1 hp hz).1
  exact ⟨a.1,l,ht,Nat.le_trans hl.length_le (he.1 a ha).2.1,
    fun e he' => support he (List.mem_flatMap.mpr ⟨a,ha,hl.subset he'⟩)⟩

omit [DecidableEq U] in
theorem diameter (he : Mapped phys v G f L C p) (h : Rich f b k)
    (hk : 0 < k) {x y : U} (hx : Active phys v (union G f p) x)
    (hy : Active phys v (union G f p) y) : AtMost phys (union G f p) (4*L) (x,y) := by
  obtain ⟨a,l,tl,hl,sl⟩ := access he hx
  obtain ⟨c,r,tr,hr,sr⟩ := access he hy
  let i : Ticket n k := (c,⟨0,hk⟩)
  obtain ⟨ht,hw,hs⟩ := reach h a i
  have hc : Connects (Pad.via v id) (graph f) 2 (v a,v c) (half h a i) :=
    ⟨Pad.push_walk v ht,hw,hs⟩
  obtain ⟨tm,hm,sm⟩ := lift_connects he hc
  refine ⟨_,.join (.flip tl) (.join tm tr),?_,?_⟩
  · rw [List.length_append,List.length_append]; omega
  · intro e em
    rcases List.mem_append.mp em with hm|hm
    · exact sl _ hm
    rcases List.mem_append.mp hm with hm|hm
    · exact support he (sm _ hm)
    · exact sr _ hm
end LocalGraph
