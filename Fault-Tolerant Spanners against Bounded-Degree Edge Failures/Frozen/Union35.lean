prelude
import Sample35
namespace Appendix
open JointCover Host Fabric
variable {A E V : Type} [DecidableEq E] {ends : A → V × V} {phys : E → V × V}
  {xs : List A} {G : List E} {L c n : Nat} {b : A → List E}

omit [DecidableEq E] in
theorem emptyEnds {x y : V} {p : List E} (ht : Trail phys x y p) (he : p = []) :
    x = y := by
  induction ht with
  | stay => rfl
  | step => contradiction
  | flip _ ih => exact (ih he).symm
  | join _ _ h k =>
    obtain ⟨hp,hq⟩ := List.append_eq_nil_iff.mp he
    exact (h hp).trans (k hq)

theorem totalBound (off : ∀ a ∈ xs, (ends a).1 ≠ (ends a).2)
    (hn : 0 < n) (embed : Embeds ends phys xs G L c b) :
    mass xs (fun _ => 1) ≤ G.length*n*c := by
  have sub : xs.flatMap b ⊆ G := by
    intro e he
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp he
    exact (embed.1 a ha).2.2 _ hp
  calc
    _ ≤ mass xs (fun a => mass (b a) (fun _ => 1)) := by
      apply mono
      intro a ha
      rw [mconst,Nat.mul_one]
      exact List.length_pos_iff.mpr fun he => off a ha (emptyEnds (embed.1 a ha).1 he)
    _ = mass (xs.flatMap b) (fun _ => 1) := (mjoin _ _ _).symm
    _ ≤ mass G (fun _ => 1) * c := charge (fun _ h => sub h) embed.2 _
    _ ≤ _ := by rw [mconst,Nat.mul_one]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn)

def project (f : A × Nat → List E) (a : A) := f (a,0)

theorem oneJob (xs : List A) :
    jobs xs (fun _ => 1) = xs.map (fun a => (a,0)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (a,0) :: jobs xs (fun _ => 1) = (a,0) :: xs.map _
    rw [ih]

theorem oneEmbed {f : A × Nat → List E}
    (h : Embeds (fun z => ends z.1) phys (jobs xs (fun _ => 1)) G L c f) :
    Embeds ends phys xs G L c (project f) := by
  rw [oneJob] at h
  refine ⟨fun a ha => h.1 (a,0) (List.mem_map.mpr ⟨a,ha,rfl⟩),?_⟩
  intro e
  have hu := h.2 e
  rw [List.flatMap_map] at hu
  exact hu

def output (G : List E) (xs : List A) (b : A → List E) :=
  G.filter (fun e => decide (e ∈ xs.flatMap b))

theorem support (embed : Embeds ends phys xs G L c b) {e : E} :
    e ∈ output G xs b ↔ e ∈ xs.flatMap b := by
  simp only [output,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right, fun hu => ⟨?_,hu⟩⟩
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hu
  exact (embed.1 a ha).2.2 _ hp

variable [DecidableEq A]

/-- Any named virtual routing lifts through this same sampled path union. -/
def Preserves (ends : A → V × V) (phys : E → V × V) (xs : List A)
    (H : List E) (L c : Nat) (b : A → List E) : Prop :=
  ∀ (U : Type) (g : U → V × V) (D : List U) (R k : Nat) (r : U → List A),
    Embeds g ends D xs R k r →
      Embeds g phys D H (R*L) (c*k) (fun u => (r u).flatMap b)

theorem preserves (embed : Embeds ends phys xs G L c b) :
    Preserves ends phys xs (output G xs b) L c b := by
  intro U g D R k r route
  constructor
  · intro u hu
    obtain ⟨ht,hl,hs⟩ := lift_connects embed (route.1 u hu)
    exact ⟨ht,hl,fun e he => (support embed).mpr (hs e he)⟩
  · intro e
    have sub : D.flatMap r ⊆ xs := by
      intro a ha
      obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ha
      exact (route.1 u hu).2.2 a hm
    have hc := embed.2 e
    rw [mjoin] at hc
    rw [← List.flatMap_assoc,mjoin]
    exact Nat.le_trans (charge (fun _ h => sub h) route.2 _) (Nat.mul_le_mul_right k hc)

end Appendix
