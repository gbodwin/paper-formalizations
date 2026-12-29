prelude
import Average37
namespace Twin
open JointCover Host Fabric
variable {V E A : Type} {g : A → V × V} {phys : E → V × V} {G : List E}
  {xs : List A} {D : A → Nat} {L c B : Nat} {F : A → Bag E}

def mirror (F : A → Bag E) (k : Key A) : Bag E :=
  if k.2 then (F k.1).map (fun z => (z.1,rev z.2)) else F k.1

structure Full [DecidableEq E] (g : A → V × V) (phys : E → V × V) (xs : List A)
    (G : List E) (D : A → Nat) (L c B : Nat) (F : A → Bag E) : Prop where
  den : 0 < B
  path : ∀ a ∈ xs, ∀ z ∈ F a, Walk phys G (g a).1 (g a).2 z.2 ∧ z.2.length ≤ L
  value : ∀ a ∈ xs, mass (F a) Prod.fst = D a * B
  capacity : ∀ e ∈ G, mass xs (fun a => mass (F a) (fun z => z.1 * uses e z.2)) ≤ c*B

theorem copied (F : A → Bag E) (a : A) (d : Bool) :
    mass (mirror F (a,d)) Prod.fst = mass (F a) Prod.fst := by
  cases d <;> simp [mirror,mapMass]

variable [DecidableEq E]

theorem copiedLoad (xs : List A) (F : A → Bag E) (e : E) (d : Bool) :
    traffic xs (mirror F) (e,d) =
      mass xs (fun a => mass (F a) (fun z => z.1 * uses e z.2)) := by
  rw [traffic,paired]
  apply list_congr
  intro a _
  simp only [mirror,ite_true,Bool.false_eq_true,ite_false,mapMass,reverseCost]
  rw [← mplus]
  exact list_congr fun _ _ => by rw [← Nat.mul_add,← both e d];rfl

theorem doubleValue (h : Full g phys xs G D L c B F) :
    score xs (mirror F) = (2*mass xs D)*B := by
  rw [score,paired,Nat.two_mul,Nat.add_mul,← mscale,← mplus]
  exact list_congr fun a ha => by rw [copied,copied,h.value a ha]

theorem opposite (h : Full g phys xs G D L c B F) :
    Legal g phys xs G L (mirror F) := by
  rintro ⟨a,_|_⟩ ha z hz
  · exact h.path a ha z hz
  · simp only [mirror,ite_true] at hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ht,hl⟩ := h.path _ ha _ hw
    exact ⟨reverse ht,by simpa [rev] using hl⟩

theorem saturated [DecidableEq A] (nd : xs.Nodup) (h : Full g phys xs G D L c B F) :
    Feasible xs G D c (mirror F) ⟨1,B⟩ := by
  refine ⟨h.den,?_⟩
  rintro (⟨a,d⟩|⟨e,d⟩) hu
  · have ha : a ∈ xs := stub_mem.mp hu
    rw [fits,stub_use nd ha,copied,h.value a ha]
    simp [cap]
  · have he : e ∈ G := road_mem.mp hu
    rw [fits,road_use,copiedLoad,Nat.one_mul]
    exact h.capacity _ he

/-- Orient the inventory of a feasible named routing, preserving all edge counts. -/
theorem full_of_embedding {b : A × Nat → List E}
    (em : Embeds (fun z => g z.1) phys (Appendix.jobs xs D) G L c b) :
    ∃ F, Full g phys xs G D L c 1 F := by
  classical
  have ok (z : A × Nat) : ∃ p, z ∈ Appendix.jobs xs D →
      Walk phys G (g z.1).1 (g z.1).2 p ∧ p.length ≤ L ∧
      ∀ e, uses e p = mass (b z) (hit e) := by
    by_cases h : z ∈ Appendix.jobs xs D
    · obtain ⟨ht,hl,hs⟩ := em.1 z h
      obtain ⟨p,hp,he,hw⟩ := orient ht (fun _ hu => hs _ hu)
      exact ⟨p,fun _ => ⟨hp,he ▸ hl,hw⟩⟩
    · exact ⟨[],fun hz => False.elim (h hz)⟩
  obtain ⟨p,hp⟩ := Classical.skolem.mp ok
  let F := fun a => (List.range (D a)).map fun i => (1,p (a,i))
  have member (a : A) (ha : a ∈ xs) (i : Nat) (hi : i ∈ List.range (D a)) :
      (a,i) ∈ Appendix.jobs xs D := Appendix.tagged.mpr ⟨ha,List.mem_range.mp hi⟩
  refine ⟨F,by decide,?_,?_,?_⟩
  · intro a ha z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have hu := hp (a,i) (member a ha i hi)
    exact ⟨hu.1,hu.2.1⟩
  · intro a _
    simp [F,mapMass,mconst]
  · intro e _
    have he := em.2 e
    rw [mjoin,Appendix.jobs,mjoin] at he
    rw [Nat.mul_one]
    apply Nat.le_trans _ he
    apply mono
    intro a ha
    rw [mapMass,mapMass]
    exact mono fun i hi => Nat.le_of_eq (by
      rw [Nat.one_mul]; exact (hp _ (member a ha i hi)).2.2 _)
end Twin
