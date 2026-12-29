import Spanning.CloudRegular
import Spanning.PackedDensity

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} [Fintype V] {s h n q : ℕ} {a b : PortPair V s}
    {w z : World V s} {i j : Bool}
    (rank : PortPair V s ↪ ℕ) (L : Bundle V s ≃ Vertex n)

theorem law_mate (m : w ∈ law a b h i) : w.M.mate a = b :=
  ((in_cloud _ _ _).mp m).2 (a,b) (mem_singleton_self _)

theorem common_edge (m : w ∈ law a b h i) (u : z ∈ law a b h j) :
    w.M.read rank L a = z.M.read rank L a :=
  w.M.read_same rank L z.M a ((law_mate m).trans (law_mate u).symm)

theorem planted_cut (m : w ∈ law a b h true) :
    cross (w.M.expanded rank L).graph (Packed.lifted L w.color) = {w.M.read rank L a} := by
  have ma := law_mate m
  obtain ⟨⟨diff,mono,_⟩,_⟩ := (in_cloud _ _ _).mp m
  change w.color a.1 ≠ w.color b.1 at diff
  apply (w.M.packed rank).bridge L w.color (w.M.select rank a)
  intro f
  change w.color f.val.1 ≠ w.color (w.M.mate f.val).1 ↔ f = w.M.select rank a
  have cut (x : PortPair V s) (e : x = a ∨ x = b) :
      w.color x.1 ≠ w.color (w.M.mate x).1 := by
    rcases e with rfl|rfl
    · rwa [ma]
    · rw [← ma,w.M.inv,ma]; exact diff.symm
  constructor
  · intro u
    rw [← w.M.select_rep rank f]
    by_cases x : f.val = a
    · rw [x]
    by_cases y : f.val = b
    · rw [y,← ma,w.M.select_mate]
    exact (u (mono _ x y)).elim
  · rintro rfl
    apply cut
    unfold Matching.select
    split
    · exact Or.inl rfl
    · exact Or.inr ma

noncomputable def accept (T : Tree n Bool q) (w : World V s) :=
  (T.run (w.M.expanded rank L)).1

variable [DecidableEq V]

theorem query_gap (T : Tree n Bool q)
    (size : (24*(q*(s*s))+1)*(2*(q*(s*s))+3)+(2*(q*(s*s))+3) ≤ h) :
    let S := law a b h true
    let U := law a b h false
    12*yes S (accept rank L T)*U.card ≤
      12*yes U (accept rank L T)*S.card + S.card*U.card := by
  let c := q*(s*s)
  let d := 24*c+1
  let Q := Cells.simulate rank L T
  have e : decision World.M Q = accept rank L T := by
    funext x
    unfold decision accept Q
    rw [Cells.exact_cost]
  have g := matching_gap (a := a) (b := b) (d := d) (q := c) Q size
    (fun _ w _ => Cells.probe_bound rank L w.M T)
  dsimp only at g ⊢
  rw [e] at g
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by unfold d;omega)
  unfold d at *
  linarith [Nat.zero_le ((law a b h true).card*(law a b h false).card)]

end Spanning.Lower.Exposure
