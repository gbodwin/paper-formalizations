prelude
import Exchange55
namespace Splice55
open JointCover Fabric Cheapest39
variable {V E : Type} [DecidableEq V] [DecidableEq E] {g : E → V × V}
  {F G : List E} {P : Plan E E} {d c R : Nat}

def clean (g : E → V × V) (j : E × List E) :=
  (j.1,Cheapest39.path g j.2 j.2.length (Separate55.cost (fun _ => 0) j.2.length) (g j.1))

theorem clean_ok {j : E × List E} (t : Trail g (g j.1).1 (g j.1).2 j.2) :
    Trail g (g j.1).1 (g j.1).2 (clean g j).2 ∧
    Separate55.Simple g (g j.1) (clean g j).2 ∧ (clean g j).2 ⊆ j.2 := by
  let w := Separate55.cost (fun _ : E => 0) j.2.length
  have c : Connects g j.2 j.2.length (g j.1) j.2 := ⟨t,Nat.le_refl _,fun _ h => h⟩
  have h := (optimum c w).1
  exact ⟨h.1,Separate55.tight (w:=fun _ => 0) h (fun _ v => (optimum v w).2),fun _ => h.2.2 _⟩

theorem corrected (h : Routes g g F G d R c P) (lt : c<d) :
    ∃ Q, Routes g g F G d G.length c Q ∧ (Q.map Prod.fst).Perm (P.map Prod.fst) ∧
      independent F Q ∧ ∀ j ∈ Q, Separate55.Simple g (g j.1) j.2 := by
  obtain ⟨Z,validZ,m,pm,none⟩ := clearing
    (show valid g F d c P from ⟨fun j a => (h.1 j a).1,h.2⟩) lt
  have sub (j) (hj : j ∈ Z) : j.2 ⊆ G := by
    intro e he
    have eZ : e ∈ used Z := List.mem_flatMap.mpr ⟨_,hj,he⟩
    have yes := summand eZ (hit e)
    rw [m] at yes
    by_cases ex : e ∈ used P
    · obtain ⟨r,a,b⟩ := List.mem_flatMap.mp ex
      exact (h.1 _ a).2.2 e b
    have z : mass (used P) (hit e) ≤ mass (used P) (fun _ => 0) := by
      apply mono
      intro x hx
      simp [hit,show x≠e by intro eq;exact ex (eq ▸ hx)]
    rw [mconst,Nat.mul_zero] at z
    simp [hit] at yes
    omega
  refine ⟨Z.map (clean g),⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro j hj
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp hj
    obtain ⟨t,b,s⟩ := clean_ok (validZ.1 _ a)
    have l := List.Subset.trans s (sub _ a)
    exact ⟨t,b.1.length_le_of_subset l,fun _ => @l _⟩
  · intro e he
    simpa [mass,List.map_map,Function.comp_def,clean] using validZ.2.1 e he
  · intro e
    apply Nat.le_trans _ (validZ.2.2 e)
    rw [used,used,mjoin,mjoin,mapMass]
    apply mono
    intro j hj
    obtain ⟨_,b,s⟩ := clean_ok (validZ.1 _ hj)
    simpa using charge (fun _ h => s h) (oneHit b.1) (hit e)
  · simpa [List.map_map,Function.comp_def,clean] using pm
  · intro j hj
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp hj
    exact fun e he m => none u a e he ((clean_ok (validZ.1 u a)).2.2 m)
  · intro j hj
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp hj
    exact (clean_ok (validZ.1 u a)).2.1
end Splice55
