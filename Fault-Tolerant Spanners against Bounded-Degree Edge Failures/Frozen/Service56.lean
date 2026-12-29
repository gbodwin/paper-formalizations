prelude
import Charge56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}

variable {J : Type} [DecidableEq J] {Z : BoxList J (Fin N) b T} {js : List J}
    {C M : Nat}

def push {E F A : Type} (b : A → List E) (p : Plan F A) : Plan F E :=
  p.map fun job => (job.1, job.2.flatMap b)

theorem compose {V E F A : Type} [DecidableEq A] [DecidableEq E] [DecidableEq F]
    {phys : E → V × V} {src : F → V × V} {virt : A → V × V}
    {G : List E} {links : List A} {F' : List F} {p : Plan F A}
    {L C d R c : Nat} {b : A → List E} (he : Embeds virt phys links G L C b)
    (hp : Routes src virt F' links d R c p) :
    Routes src phys F' (links.flatMap b) d (R*L) (C*c) (push b p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro job h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact lift_connects he (hp.1 j hj)
  · intro e h
    simpa [mass, push, Function.comp_def] using hp.2.1 e h
  · intro e
    have hs : ∀ a ∈ used p, a ∈ links := by
      intro a h
      obtain ⟨j, hj, ha⟩ := List.mem_flatMap.mp h
      exact (hp.1 j hj).2.2 a ha
    have hc := he.2 e
    rw [mjoin] at hc
    have heq : used (push b p) = (used p).flatMap b := by
      simp only [used, push, List.flatMap_map, List.flatMap_assoc]
    rw [heq, mjoin]
    exact Nat.le_trans (charge hs hp.2.2 _) (Nat.mul_le_mul_right c hc)



theorem universal (pad : PaddedPower id (power G h) js Z q r)
    {paths : Grid.Wire J Pad.Word → Graph N}
    (embed : Embeds (wireEnds Z) id (js.flatMap (arcs Z)) G M C paths)
    (bb : p+p≤b) (X : Graph N) (localX : Local (Coordinate.Adj G) h X) (cap : Directed id X p) :
    ∃ a, Routes X.get id (LocalGraph.vs X.length) G 1 (2*T*M) (C*(2*T)) a := by
  let I := LocalGraph.vs X.length
  have incidentCap : ∀ v, load X.get I v ≤ b := by
    intro v
    have z : load X.get I v = load id X v := WalkMix.enumerate X (incident id v)
    rw [z]
    apply Nat.le_trans _ (Nat.le_trans (Nat.add_le_add (cap false v) (cap true v)) bb)
    rw [←mplus];apply mono
    rintro ⟨x,y⟩ _
    simp only [incident,port,hit,id_eq]
    by_cases a : x=v <;> by_cases c : y=v <;> simp [a,c]
  let A := Grid.Wire J Pad.Word
  have choose : ∀ j, ∃ plan : Plan (Fin X.length) A, j ∈ js →
      Routes X.get (wireEnds Z) (restrictTo X.get (hasNode Z j) I) (arcs Z j) 1 (2*T) (2*T) plan := by
    intro j
    by_cases hj : j ∈ js
    · obtain ⟨p,hp⟩ := route_local (routerHere Z j X.get) incidentCap (Nat.le_of_eq (Nat.mul_one b))
      exact ⟨p,fun _ => hp⟩
    exact ⟨[],fun m => (hj m).elim⟩
  obtain ⟨plans,cert⟩ := Classical.skolem.mp choose
  have cover : ∀ i ∈ I, ∃ j ∈ js, inside (hasNode Z j) (X.get i) = true := by
    intro i _
    exact pad.covers _ (fromNear (localX _ (X.get_mem i)))
  have u := JointCover.combine pad.distinct (fun j _ => tag Z j) cover cert
  have z := compose embed u
  refine ⟨_,fun j hj => ⟨(z.1 j hj).1,(z.1 j hj).2.1,?_⟩,z.2⟩
  intro e he
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp ((z.1 j hj).2.2 e he)
  exact (embed.1 _ ha).2.2 _ hp
end Pure56
