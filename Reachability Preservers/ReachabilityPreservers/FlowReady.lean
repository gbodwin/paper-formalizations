import ReachabilityPreservers.FlowInput
namespace ReachabilityPreservers.Network
open Finset Run FM
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ} {x y : Table V}

theorem respect (e : ∀ i ∈ vars G Q d, x i = y i) :
    ∀ f ∈ rows G Q d, f x = f y := by
  have val (p) (m : p ∈ Q) := e _ (val_mem G d m)
  have fl (p) (m : p ∈ Q) (i) (l : i < d) (a) : flow G x p i a = flow G y p i a := by
    simp only [flow,e _ (arc_mem G m l a)]
  have bal (k) (m : k ∈ nodes Q d) : balance G d k x = balance G d k y := by
    obtain ⟨mp,mu⟩ := mem_product.mp m
    have l : k.2.1 ≤ d := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp mu).1)
    unfold balance
    congr 1
    · unfold incoming
      split
      · rw [val _ mp]
      next t => exact sum_congr rfl fun _ _ => fl _ mp _ (by omega) _
    unfold outgoing
    split
    · rw [val _ mp]
    next t => exact sum_congr rfl fun _ _ => fl _ mp _ (by omega) _
  simp only [rows,mem_union,or_imp,forall_and,forall_mem_image,mem_singleton,forall_eq]
  refine ⟨?_,fun p m => by rw [upper,upper,val p m],?_,bal,fun k m => by rw [bal k m]⟩
  · rw [total,total,sum_congr rfl val]
  intro k m
  obtain ⟨p,u⟩ := mem_product.mp m
  rw [budget,budget,e _ (cap_mem Q d (mem_filter.mp u).1)]
  exact congrArg (_ - ·) (sum_congr rfl fun i l => fl _ p i (mem_range.mp l) _)

theorem ready (yes : ∃ y, Valid G Q d y) : (program G Q d).Ready := by
  constructor
  · intro f m
    obtain ⟨v,u,rfl⟩ := List.mem_map.mp m
    exact ⟨coord v,fun _ _ h => h _ (List.mem_toFinset.mpr u)⟩
  · intro t m
    have u := labels_ok.mp (show ∃ j ∈ labels G Q d, constraint G Q d j = constraint G Q d t
      from ⟨t,m,rfl⟩)
    refine ⟨rows_aff _ _ _ _ u,fun x y h => ?_⟩
    change ∀ i ∈ (keys G Q d).toFinset, x i = y i at h
    rw [keyset] at h
    exact respect h _ u
  · refine ⟨sigma G (fun e (x : Table V) => x (.cap e)) (fun _ _ => coord _),?_⟩
    intro x y h
    change ∀ i ∈ (keys G Q d).toFinset, x i = y i at h
    rw [keyset] at h
    exact sum_congr rfl fun _ m => h _ (cap_mem Q d m)
  · simpa only [feasible_iff]
  intro y h
  exact sum_nonneg fun _ m => domain_iff.mp (domain_ok.mp h) _ (cap_mem Q d m)

def price (G : Graph V) (z : Run.Trace (Tag V)) : Cert.Dual V :=
  let v := fun t => z (fun j => if j = t then 1 else 0)
  ⟨v .half,fun p => v (.unit p),
    fun p e => if e ∈ arcs G then v (.cost (p,e)) else 0,
    fun p i u => v (.supply (p,i,u))-v (.demand (p,i,u))⟩

omit [Fintype V] in
theorem weights {L : List (Tag V)} {z : Run.Trace (Tag V)} (h : Lin L z) :
    Weights G (price G z) := by
  have b (k : Tag V) : 0 ≤ z (fun j => if j=k then 1 else 0) :=
    h.nn fun _ _ => by split <;> simp
  refine ⟨b _,fun _ => b _,?_,fun p e l => by simp [price,l]⟩
  intro p e
  simp only [price];split
  · exact b _
  exact le_rfl
end ReachabilityPreservers.Network
