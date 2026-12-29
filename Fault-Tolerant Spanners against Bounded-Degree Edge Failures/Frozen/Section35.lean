prelude
import Union35
namespace Appendix
open JointCover Host Fabric Sample
variable {A E V : Type} [DecidableEq A] [DecidableEq E]
  {ends : A → V × V} {phys : E → V × V}
  {xs : List A} {G : List E} {L c n B j W : Nat} {p : A → List (List E)}

def Success (ends : A → V × V) (phys : E → V × V) (xs : List A)
    (G : List E) (L C budget : Nat) (f : A × Nat → List E) : Prop :=
  let b := project f
  let H := output G xs b
  H.Nodup ∧ H ⊆ G ∧ (∀ e, e ∈ H ↔ e ∈ xs.flatMap b) ∧ H.length ≤ budget ∧
    Embeds ends phys xs H L C b ∧ Preserves ends phys xs H L C b

theorem succeeds {f : A × Nat → List E} {N : Nat}
    (ng : G.Nodup) (size : xs.length ≤ N)
    (ok : Embeds (fun z => ends z.1) phys (jobs xs (fun _ => 1)) G L c f) :
    Success ends phys xs G L c (N*L) f := by
  have em := oneEmbed ok
  have nd : (output G xs (project f)).Nodup := ng.filter _
  refine ⟨nd,(fun _ he => (List.mem_filter.mp he).1),fun _ => support em,?_,⟨?_,em.2⟩,preserves em⟩
  · apply Nat.le_trans (nd.length_le_of_subset (fun _ he => (support em).mp he))
    exact Nat.le_trans (length_budget (fun a ha => (em.1 a ha).2.1)) (Nat.mul_le_mul_right _ size)
  · intro a ha
    exact ⟨(em.1 a ha).1,(em.1 a ha).2.1,fun e he =>
      (support em).mpr (List.mem_flatMap.mpr ⟨a,ha,he⟩)⟩

variable [DecidableEq V]

/-- A single Section 5.2 call after fixing the sampled virtual edge set.
The host and distances give feasibility. The conditional inequality is the
external approximation promise for the supplied path decomposition. -/
theorem conditioned {S : List V} {h : Nat}
    (ng : G.Nodup) (mg : 0 < G.length) (hn : 0 < n) (hc : 0 < c) (hj : 400*j ≤ c)
    (nd : xs.Nodup) (off : ∀ a ∈ xs, (ends a).1 ≠ (ends a).2)
    (inside : ∀ a ∈ xs, (ends a).1 ∈ S ∧ (ends a).2 ∈ S)
    (geo : ∀ u ∈ S, ∀ v ∈ S, AtMost phys G h (u,v))
    (deg : ∀ v, JointCover.load ends xs v ≤ W)
    (host : HostRouter phys ends G h W L c)
    (hb : 0 < B)
    (cap : ∀ a ∈ xs, (p a).length ≤ B)
    (approx : (∃ b, Embeds ends phys xs G L c b) →
      100*(G.length*n*c)*(xs.length*B) ≤
        (100*(G.length*n*c)+1)*mass xs (fun a => (p a).length))
    (short : ∀ a ∈ xs, ∀ r ∈ p a, Connects phys G L (ends a) r)
    (simple : ∀ a ∈ xs, ∀ r ∈ p a, r.Nodup)
    (edge : ∀ e ∈ G, mass xs (fun a => mass (p a) (fun r => mass r (hit e))) ≤ c*B) :
    let U := samples xs (fun _ => 1) p
    0 < U.length ∧
    count U (fun f => ¬ Success ends phys xs G L (11*c/10) (S.length*W*L) f) *
      2^j ≤ G.length * U.length := by
  have feas := host xs nd (fun a ha => geo _ (inside a ha).1 _ (inside a ha).2) deg
  obtain ⟨b,em⟩ := feas
  have sup : Supply ends phys xs (fun _ => 1) G L c (G.length*n*c) B p := by
    refine ⟨nd,fun _ _ => by decide,hb,Nat.mul_pos (Nat.mul_pos mg hn) hc,
      totalBound off hn em,fun a ha => by simpa using cap a ha,?_,short,simple,edge⟩
    rw [mconst,Nat.mul_one]
    exact approx ⟨b,em⟩
  have size : xs.length ≤ S.length*W := by
    calc
      _ = mass xs (fun _ => 1) := by rw [mconst,Nat.mul_one]
      _ ≤ mass xs (fun a => mass S (fun v => incident ends v a)) := by
        apply mono
        intro a ha
        simpa [incident] using summand (inside a ha).1 (fun v => incident ends v a)
      _ = mass S (fun v => JointCover.load ends xs v) := swapMass xs S (fun a v => incident ends v a)
      _ ≤ mass S (fun _ => W) := mono (fun v _ => deg v)
      _ = _ := mconst _ _
  obtain ⟨hp,_,_,ht⟩ := rounding sup hc hj
  refine ⟨hp,Nat.le_trans (Nat.mul_le_mul_right _ ?_) ht⟩
  rw [← Nat.mul_one (count _ _)]
  conv => rhs; rw [count]
  apply weighted
  intro f _ fail
  exact Nat.le_of_eq (Sample.yes (fun he => fail (succeeds ng size he))).symm

end Appendix
