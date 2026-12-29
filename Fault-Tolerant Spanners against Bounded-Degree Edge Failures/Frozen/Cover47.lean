prelude
import Pair47
namespace Duo47
open JointCover LocalGraph Event38 WalkMix ClusterLaw Grid Fabric
variable {J U F : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
 {n : J → Nat} {v : ∀ i, V (n i) → U} {S : J → U → Bool} {phys : F → U × U}
 {G : List F} {js : List J} {q h W a T N L c : Nat} {f : Draw n}

abbrev Paths (n : J → Nat) (F : Type) := ∀ i, E (n i) → List F
def labels (js : List J) (f : Draw n) := js.flatMap (ClusterLaw.wires f)
def allReady (js : List J) (W a T : Nat) (f : Draw n) :=
  ∀ i ∈ js, Ready W a T (f i)
def cost (N T : Nat) := costLimit N (40*T) 64

theorem limit {s : Nat} (le : s ≤ N) : cost s T ≤ cost N T := by
  have hl : s.log2 ≤ N.log2 := by
    by_cases h : s = 0
    · subst s;exact Nat.zero_le _
    exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr (Nat.lt_of_le_of_lt le Nat.lt_log2_self))
  unfold cost costLimit allowance cap LocalGraph.bits
  omega

theorem cover (geo : ClusterLaw.Geometry phys G js v S q h 1)
    (order : ∀ i ∈ js, n i ≤ N) (ready : allReady js W a T f) :
    Cover phys (ClusterLaw.ends v) G js S (ClusterLaw.wires f) Sigma.fst
      q W h (floorLoad W a) (80*T) (cost N T) := by
  have uniq (i : J) : (ClusterLaw.wires f i).Nodup :=
    uniqMap (simple (f i)) (ClusterLaw.injective i)
  refine ⟨geo.distinct,fun i _ => ClusterLaw.tagged f i,
    uniqJoin geo.distinct Sigma.fst uniq (ClusterLaw.tagged f),geo.covers,?_,geo.overlap,?_,?_⟩
  · intro i hi e he
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
    exact geo.diameter i hi _ _
  · intro i hi z
    have t := Pad.project_degree (g := id) (links := graph (f i)) (v i) z
      (fun _ _ => ⟨mem _,mem _⟩) (ready i hi).high (geo.fibers i hi z)
    rw [Nat.mul_one] at t
    rw [load,ClusterLaw.wires,mapMass]
    exact t
  · intro i hi
    obtain ⟨lift,hl⟩ := geo.lift i hi
    have u : RoutesAll (f i) (floorLoad W a) (40*T) 64 :=
      fun A _ g ds nd hd => (ready i hi).every A g ds nd
        (fun t x => Nat.le_trans (hd t x) ((ready i hi).low x))
    apply ClusterLaw.rename_router
    exact Pad.project_router (v i) lift (fun z hz => ⟨rfl,hl z hz⟩)
      (by omega) (limit (order i hi)) (WalkMix.router u (Pad.via lift phys))

omit [DecidableEq J] [DecidableEq F] in
theorem orders (geo : ClusterLaw.Geometry phys G js v S q h 1)
    {nodes : List U} (all : ∀ x, x ∈ nodes) :
    mass js n ≤ nodes.length*q := by
  apply Nat.le_trans (m := mass js (fun i => mass nodes (fun z => present (S i) z)))
  · apply mono
    intro i hi
    apply Nat.le_trans (m := mass (vs (n i)) (fun x => mass nodes (fun z => hit z (v i x))))
    · have hm : n i = mass (vs (n i)) (fun _ => 1) := by simp [mconst]
      refine Nat.le_trans (Nat.le_of_eq hm) ?_
      apply mono
      intro x _
      simpa [hit] using summand (all (v i x)) (fun z => hit z (v i x))
    · rw [swapMass _ _ (fun x z => hit z (v i x))]
      apply mono
      intro z _
      simpa using geo.fibers i hi z
  · rw [swapMass js nodes (fun i z => present (S i) z)]
    exact Nat.le_trans (mono (z := fun _ => q) fun z _ => geo.overlap z) (Nat.le_of_eq (mconst _ _))
end Duo47
