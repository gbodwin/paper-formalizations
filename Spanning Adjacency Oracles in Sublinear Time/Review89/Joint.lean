import Review89.Sampling
import Spanning.OutputThree

namespace Spanning.Review89.Sampling
open Color Finset
variable {n δ r : ℕ} {G : Graph (Vertex n)}

/- Proposed p.18 estimate. This uses the actual joint experiment and answer3
with the minimum degree as scale, without a regularity assumption. -/
open Classical in
theorem joint (s : Simple G) (hn : 1 < n) (dp : 0 < δ)
    (low : ∀ v, δ ≤ deg G v) (rp : 0 < r) (band : r*n ≤ Scan.volume G) :
    let E := runs G δ 1 r
    let L := Nat.clog 2 n
    E.Nonempty ∧ 2^(25*L) * (E.filter fun z =>
      ¬ (Spanner G (answer3 G δ 1 z) 3 ∧
        δ*r*(answer3 G δ 1 z).card ≤ 3*(n*(426*L))*Scan.volume G)).card ≤
      (n+1+n^2) * E.card := by
  classical
  intro E L
  refine ⟨runs_live G dp 1 r,?_⟩
  have scale : δ ≤ 1*n := by
    let v : Vertex n := ⟨0,by omega⟩
    have a := (low v).trans (card_le_univ (nb G v))
    simpa using a
  have hx := centers_ok G (by simpa using hn) dp (show 0 < 1 by decide)
    (fun v => by rw [one_mul]; exact (low v).trans (deg_le G v))
  rw [Fintype.card_fin] at hx
  let F := pool G (samples n 1 r)
  let Y := fun w => F.filter fun z => ¬ good G (centers G δ 1 w) r z
  have hy : ∀ w ∈ words (Vertex n) (range δ), 2^(25*L)*(Y w).card ≤ n^2*F.card := by
    intro w _
    unfold Y F samples
    rw [one_mul]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 25*L ≤ 100*L by omega))).trans (tail G _ rp (100*L))
  apply le_trans _ (trials_bound hx hy)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨live,no⟩ := mem_filter.mp hz
  by_contra out
  obtain ⟨a,b⟩ := trials_safe live out
  obtain ⟨hc,he⟩ := mem_product.mp live
  have h := center_supply hc a
  simp only [Fintype.card_fin] at h
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have few := small_centers scale lp h.2
  have ok : good G (centers G δ 1 z.1) r z.2 := by
    by_contra neg
    exact b (mem_filter.mpr ⟨he,neg⟩)
  apply no
  refine ⟨regular_three (spoke G _ z.1) _ (stream_ok he),?_⟩
  have d : δ ≤ n*(426*L) := by
    rw [one_mul] at scale
    exact scale.trans (Nat.le_mul_of_pos_right n (by omega))
  have mem : z.2 ∈ pool G (r*(100*L)) := by
    simpa only [samples,one_mul] using he
  apply density s h.1 mem ok band d
  rw [mul_comm δ]
  exact few.trans (le_of_eq (by ring))

end Spanning.Review89.Sampling
