import PackGreedy
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

variable {u v a : Rows P V}

theorem volumeBound (nd : s.Nodup) (inS : u ⊆ s)
    (minD : ∀ z ∈ s, d ≤ mass s Prod.snd z.2)
    (un : u.Nodup) (r : P) :
    d*mass u Prod.fst r ≤ s.length := by
  let xs := select u (fun z => z.1=r)
  have n : (xs.map Prod.snd).Nodup := mapDistinct (sub.nodup un)
    (fun _ a _ b e => Prod.ext ((sel.mp a).2.trans (sel.mp b).2.symm) e)
  have le : total xs (fun _ => d) ≤ total xs (fun z => mass s Prod.snd z.2) :=
    mon (fun _ m => minD _ (inS (sel.mp m).1))
  rw [Dye.const,Nat.mul_comm] at le
  let t := select s (fun z => z.2 ∈ xs.map Prod.snd)
  have h := Time.Nest.totalMass (l:=t) (f:=Prod.snd) n (fun _ m => (sel.mp m).2)
  have b : total xs (fun z => mass s Prod.snd z.2) ≤ total (xs.map Prod.snd) (mass t Prod.snd) := by
    simp only [total,List.map_map]
    apply mon (s:=xs) (f:=fun z => mass s Prod.snd z.2)
    intro z m
    apply (sub.nodup nd).length_le_of_subset
    intro y my
    obtain ⟨i,e⟩ := sel.mp my
    exact sel.mpr ⟨sel.mpr ⟨i,e.symm ▸ List.mem_map_of_mem m⟩,e⟩
  rw [h] at b
  exact Nat.le_trans le (Nat.le_trans b sub.length_le)

theorem ticket (D : Data E s ps vs) {F : Edge P V}
    (minD : ∀ z ∈ s, d ≤ mass s Prod.snd z.2) (pd : 0<d)
    (j : Match F t a u v) (src : t ⊆ s) (dst : a ⊆ s) (S : V → Prop)
    (ss : ∀ z ∈ t, S z.2) :
    Ticket v ps d (count s (fun z => S z.2)) (mass s Prod.snd) := by
  let b := select s (fun z => S z.2)
  have subu : u ⊆ b := fun _ m => sel.mpr ⟨src (j.left m),ss _ (j.left m)⟩
  have subv : v ⊆ s := List.Subset.trans j.right dst
  have eq : v.length=u.length := by simpa using congrArg List.length j.sameRows.symm
  refine ⟨pd,fun z m => D.row z (subv m),eq ▸ ?_,?_,?_,?_⟩
  · exact j.ln.length_le_of_subset subu
  · intro r
    have e : mass v Prod.fst r=mass u Prod.fst r := by
      simpa only [massMap,id_eq] using congrArg (fun l => mass l id r) j.sameRows.symm
    rw [e]
    apply volumeBound (sub.nodup D.nd) subu _ j.ln
    intro z m
    apply Nat.le_trans (minD z (sel.mp m).1)
    apply (sub.nodup D.nd).length_le_of_subset
    intro y my
    obtain ⟨i,p⟩ := sel.mp my
    exact sel.mpr ⟨sel.mpr ⟨i,p.symm ▸ (sel.mp m).2⟩,p⟩
  · intro x
    exact (sub.nodup j.rn).length_le_of_subset (fun _ m => sel.mpr ⟨subv (sel.mp m).1,(sel.mp m).2⟩)
  intro x r
  by_cases e : inc v r x
  · have g : mass (fiber v x) Prod.fst r ≤ [(r,x)].length := by
      apply (sub.nodup (sub.nodup j.rn)).length_le_of_subset
      intro z m
      exact List.mem_singleton.mpr (Prod.ext (sel.mp m).2 (sel.mp (sel.mp m).1).2)
    exact Nat.le_trans (Nat.mul_le_mul_left _ g) (by simpa using minD _ (subv e))
  have h : select (fiber v x) (fun z => z.1=r) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z m
    obtain ⟨⟨m',y⟩,q⟩ := And.intro (sel.mp (sel.mp m).1) (sel.mp m).2
    apply e; unfold inc; rw [← (show z=(r,x) from Prod.ext q y)]; exact m'
  simp [mass,count,h]

end Bridge.Clean.Hop.Packing
