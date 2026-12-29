prelude
import Apply36
namespace Flow36
open JointCover Host Fabric Sample Appendix
variable {A E V : Type} [DecidableEq A] [DecidableEq E] [DecidableEq V]
  {ends : A → V × V} {phys : E → V × V}
  {xs : List A} {G : List E} {L c n B j W : Nat} {R : A → Nat} {F : A → Table V E}

/-- From a single virtual graph through the supplied solver's edge tables to
the actual sampled path union, without any input path menu. -/
theorem section52 {S : List V} {h : Nat}
    (ng : G.Nodup) (mg : 0 < G.length) (hn : 0 < n) (hc : 0 < c) (hj : 400*j ≤ c)
    (off : ∀ a ∈ xs, (ends a).1 ≠ (ends a).2)
    (inside : ∀ a ∈ xs, (ends a).1 ∈ S ∧ (ends a).2 ∈ S)
    (geo : ∀ u ∈ S, ∀ v ∈ S, AtMost phys G h (u,v))
    (deg : ∀ v, JointCover.load ends xs v ≤ W)
    (host : HostRouter phys ends G h W L c)
    (data : Data ends phys xs (fun _ => 1) G L c B R F)
    (approx : (∃ b, Embeds ends phys xs G L c b) →
      (100*(G.length*n*c)-1)*(xs.length*B) ≤ 100*(G.length*n*c)*mass xs R) :
    let U := samples xs (fun _ => 1) (menu ends R F)
    0 < U.length ∧
    Sample.count U (fun f => ¬ Success ends phys xs G L (11*c/10) (S.length*W*L) f) *
      2^j ≤ G.length * U.length := by
  have feas := host xs data.labels (fun a ha => geo _ (inside a ha).1 _ (inside a ha).2) deg
  obtain ⟨b,em⟩ := feas
  have gap : Gap xs (fun _ => 1) R B := by
    apply from_relative (Nat.mul_pos (Nat.mul_pos mg hn) hc) (totalBound off hn em)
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
  obtain ⟨hp,_,_,ht⟩ := Flow36.rounding data gap hc hj
  refine ⟨hp,Nat.le_trans (Nat.mul_le_mul_right _ ?_) ht⟩
  rw [← Nat.mul_one (Sample.count _ _)]
  conv => rhs; rw [Sample.count]
  apply weighted
  intro f _ fail
  exact Nat.le_of_eq (Sample.yes (fun he => fail (succeeds ng size he))).symm

end Flow36
