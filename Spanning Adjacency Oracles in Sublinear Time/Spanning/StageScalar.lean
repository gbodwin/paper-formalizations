import Spanning.StageHeader
import Spanning.ClientSpanner

namespace Spanning.Stage.Start
open Scales Multi Scan GeneralRead Analysis Finset
variable {n : ℕ}

noncomputable def scalarLoop (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (s : Seeds I m r) (old : ℕ → Bool) : Memory.CPU.Task (Option (GeneralRead.Code n)) :=
  let t := run I m old
  let h := readHeader t.val
  let q := task I hn m r s
  let out := univ.toList.filterMap fun i => (q i).val
  if occurs h m then ⟨none,t.steps+9⟩
  else ⟨some ⟨h.degrees,h.cut,out⟩,t.steps+9+∑ i, ((q i).steps+14)⟩

theorem scalar_refines (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (s : Seeds I m r) (old : ℕ → Bool) :
    let x := scalarLoop I hn m r s old
    let y := loop I hn m r s
    x.val = y.val ∧ x.steps ≤ y.steps := by
  have a := run_time I m old
  simp only [scalarLoop,loop,run_matches I hn,(setup_ok I hn m).2]
  split <;> exact ⟨rfl,by dsimp only;omega⟩

theorem scalar_spanners :
    ∃ t e, Poly t ∧ Poly e ∧ Poly queryCost ∧
      ∀ (n : ℕ) (I : Input n) (hn : 2 ≤ n) (m : Mode),
      let T := Seeds I m (base m n)
      let bound := (t n:ℝ)*n*root n 2
      ∃ b : ℕ, (b:ℝ) ≤ bound ∧ Fintype.card T = 2^b ∧
        (∀ (z : T) old, adaptive I m (scalarLoop I hn m (base m n) z old).val) ∧
        rare (n^92) (fun z : T => ∀ old,
          let q := scalarLoop I hn m (base m n) z old
          let H := response m I q.val
          (q.steps:ℝ) ≤ bound ∧ Spanner I.graph H m.stretch ∧
            (H.card:ℝ) ≤ (e n:ℝ)*n*root n (degreePower m)) := by
  obtain ⟨t,e,p,u,v,a⟩ := adaptive_spanners
  refine ⟨t,e,p,u,v,fun n I hn m => ?_⟩
  obtain ⟨b,h,eq,all,g⟩ := a n I hn m
  refine ⟨b,h,eq,fun z old => ?_,?_⟩
  · rw [(scalar_refines I hn m _ z old).1]
    exact all z
  · apply g.weaken
    intro z ok old
    obtain ⟨same,cost⟩ := scalar_refines I hn m _ z old
    dsimp only
    rw [same]
    exact ⟨(Nat.cast_le.mpr cost).trans ok.1,ok.2⟩

end Spanning.Stage.Start
