prelude
import Schedule47
namespace Duo47
open JointCover LocalGraph Event38 ClusterLaw Fabric
variable {J U F : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
 {n : J → Nat} {v : ∀ i, V (n i) → U} {S : J → U → Bool} {phys : F → U × U}
 {G : List F} {js : List J} {q h W a T N L D : Nat} {f : Draw n}
 {p : Paths n F} {b : Tag n → List F}

def Simultaneous (phys : F → U × U) (js : List J) (S : J → U → Bool)
    (H : J → List F) (k R C : Nat) :=
  ∀ (A : J → List F) (fault d : Nat),
    (∀ i ∈ js, ∀ x, load phys (A i) x ≤ fault) → fault*d ≤ k →
    ∃ plans : J → Plan F F,
      (∀ i ∈ js, let ds := restrictTo phys (S i) (A i)
                 Routes phys phys ds (H i) d R C (plans i) ∧
                 ∀ e, mass ds (hit e)*d ≤ mass (plans i) (fun z => hit e z.1)) ∧
      ∀ e, mass js (fun i => mass (used (plans i)) (hit e)) ≤ C

theorem simultaneous (geo : ClusterLaw.Geometry phys G js v S q h 1)
    (order : ∀ i ∈ js, n i ≤ N) (ready : allReady js W a T f)
    (hb : Embeds (ends v) phys (labels js f) G L D b) :
    Simultaneous phys js S (pieces G f p b) (floorLoad W a) (80*T*L) (D*cost N T) := by
  intro A fault d ha hk
  have cov := cover geo order ready
  let ds := fun i => restrictTo phys (S i) (A i)
  let count := fun (r : Plan F F) e => mass r (fun z => hit e z.1)
  let pay := fun i e => mass ((wires f i).flatMap b) (hit e)
  have step (i : J) : ∃ r, i ∈ js →
      (Routes phys phys (ds i) (pieces G f p b i) d (80*T*L) (D*cost N T) r ∧
       ∀ e, mass (ds i) (hit e)*d ≤ count r e) ∧
       ∀ e, mass (used r) (hit e) ≤ pay i e * cost N T := by
    by_cases hi : i ∈ js
    · have cap (x : U) : load phys (copies d (ds i)) x ≤ floorLoad W a := by
        unfold load
        rw [copy_mass]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (filter_mass (A i) _ _) (ha i hi x))) hk
      have ins (e : F) (he : e ∈ copies d (ds i)) : inside (S i) (phys e) = true := by
        obtain ⟨z,hz,he⟩ := List.mem_flatMap.mp he
        obtain ⟨_,rfl⟩ := List.mem_replicate.mp he
        exact (List.mem_filter.mp hz).2
      obtain ⟨r,legal,num,lim⟩ := cov.routers i hi _ ins cap
      have copies_ok (e : F) : mass (ds i) (hit e)*d ≤ count (liftPlan b r) e := by
        have z := num e
        rw [copy_mass] at z
        unfold count; rw [liftPlan,mapMass]
        exact z
      have good : Routes phys (ends v) (ds i) (wires f i) d (80*T) (cost N T) r := by
        refine ⟨legal,?_,lim⟩
        intro e he
        apply Nat.le_trans _ (num e)
        rw [copy_mass]
        have h1 : 1 ≤ mass (ds i) (hit e) := by simpa [hit] using summand he (hit e)
        exact Nat.le_mul_of_pos_left _ h1
      have em : Embeds (ends v) phys (wires f i) G L D b := by
        refine ⟨fun u hu => hb.1 u (List.mem_flatMap.mpr ⟨i,hi,hu⟩),?_⟩
        intro e
        apply Nat.le_trans _ (hb.2 e)
        rw [labels,List.flatMap_assoc,mjoin js]
        exact summand hi (fun j => pay j e)
      have lifted := lift_routes em good
      have sub : (wires f i).flatMap b ⊆ pieces G f p b i := by
        rw [wires,List.flatMap_map]
        exact fun _ he => mem_piece.mpr (.inr (LocalGraph.support (project hb i hi) he))
      refine ⟨liftPlan b r,fun _ => ⟨⟨⟨?_,lifted.2⟩,copies_ok⟩,?_⟩⟩
      · intro z hz
        obtain ⟨u,l,s⟩ := lifted.1 z hz
        exact ⟨u,l,fun _ he => sub (s _ he)⟩
      · intro e
        have hs : ∀ z ∈ used r, z ∈ wires f i := by
          intro z hz
          obtain ⟨u,hu,hw⟩ := List.mem_flatMap.mp hz
          exact (legal u hu).2.2 _ hw
        have eq : used (liftPlan b r) = (used r).flatMap b := by
          simp only [used,liftPlan,List.flatMap_map,List.flatMap_assoc]
        unfold pay;rw [eq,mjoin,mjoin]
        exact charge hs lim _
    · exact ⟨[],fun h => (hi h).elim⟩
  obtain ⟨r,hr⟩ := Classical.skolem.mp step
  refine ⟨r,fun i hi => (hr i hi).1,?_⟩
  intro e
  apply Nat.le_trans (mono (z := fun i => pay i e * cost N T) (fun i hi => (hr i hi).2 e))
  rw [mscale]
  apply Nat.mul_le_mul_right
  have z := hb.2 e
  rw [labels,List.flatMap_assoc,mjoin js] at z
  exact z
end Duo47
