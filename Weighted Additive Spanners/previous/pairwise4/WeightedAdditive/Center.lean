import WeightedAdditive.Labels
open Finset
open scoped Classical
noncomputable section
namespace WA.NearExample
open N
variable {m d k : ℕ}
local notation "I" => Fin (m+1)
local notation "U" => N m d k
local notation "G" => graph m d k
local notation "H" => kept m d k
local notation "M" => (m:ℝ)
local notation "W" => ((m:ℝ)+4)

theorem ends (j : Fin k) {u w : U} (q : Lost u w ∨ Lost w u) :
    central u = 3*W ∧ Can G H (z j) u (3*W) := by
  have mid (i : I) : central (v i : U) = 3*W ∧ Can G H (z j) (v i) (3*W) := by
    refine ⟨rfl,?_⟩
    apply (((edge (.zg j i)).add (edge (.hg i)).rev).add (edge (.hv i))).weaken
    simp only [cost]
    linarith
  rcases q with q|q <;> cases q
  · refine ⟨rfl,?_⟩
    apply (((edge (.zl j)).add (edge .al).rev).add (edge .as')).weaken
    simp only [cost]
    linarith
  · exact mid _
  · exact mid _
  · exact mid _
  · exact mid _
  refine ⟨rfl,?_⟩
  apply (((edge (.zr j)).add (edge .br).rev).add (edge .bt)).weaken
  simp only [cost]
  linarith

theorem allReach (j : Fin k) (u : U) : ∃ a, Can G H (z j) u a := by
  have pa := (edge (m := m) (d := d) (.zl j)).add (edge .al).rev
  have pb := (edge (m := m) (d := d) (.zr j)).add (edge .br).rev
  have path (i : I) := (edge (d := d) (.zg j i)).add (edge (.hg i)).rev
  cases u with
  | s => exact ⟨_,pa.add (edge .as')⟩
  | t => exact ⟨_,pb.add (edge .bt)⟩
  | a => exact ⟨_,pa⟩
  | b => exact ⟨_,pb⟩
  | l => exact ⟨_,edge (.zl j)⟩
  | r => exact ⟨_,edge (.zr j)⟩
  | v i => exact ⟨_,(path i).add (edge (.hv i))⟩
  | x i o => exact ⟨_,((path i).add (edge (.hv i))).add (edge (.xv i o)).rev⟩
  | c i => exact ⟨_,pa.add (edge (.ac i))⟩
  | e i => exact ⟨_,pb.add (edge (.be i))⟩
  | g i => exact ⟨_,edge (.zg j i)⟩
  | h i => exact ⟨_,path i⟩
  | sl i => exact ⟨_,(pa.add (edge .as')).add (edge (.ls i)).rev⟩
  | tl i => exact ⟨_,(pb.add (edge .bt)).add (edge (.lt i)).rev⟩
  | z i => exact ⟨_,(edge (.zl j)).add (edge (.zl i)).rev⟩

theorem connected (hk : 0 < k) : Connected G := by
  intro u w
  obtain ⟨_,p⟩ := allReach ⟨0,hk⟩ u
  obtain ⟨_,q⟩ := allReach ⟨0,hk⟩ w
  exact ⟨_,(p.rev.add q).mono subset⟩


end WA.NearExample
