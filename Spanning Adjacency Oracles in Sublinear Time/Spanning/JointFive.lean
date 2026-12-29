import Spanning.OutputFive
import Spanning.Fallback

namespace Spanning.Color
open Finset
variable {n D C r : ℕ} {G : Graph (Vertex n)}

open Classical in
noncomputable def exception5 (G : Graph (Vertex n)) (D C r : ℕ) :=
  (runs G D C r).filter fun z => ¬ outcome5 G D C r z

theorem five_missed (hn : 1 < n) (c : Vertex n → Vertex n)
    (dp : 0 < D) (cp : 0 < C) (_rp : 0 < r)
    (upper : ∀ v, deg G v ≤ C*D) :
    2^(25*Nat.clog 2 n) * (rowFailures G (between G c) D r (samples n C r)).card ≤
      n^2 * (pool G (samples n C r)).card := by
  have p : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have h := row_cover (G := G) (between G c) (between_sub G c)
    (fun v x _ => upper x) (Nat.mul_pos cp dp)
    (Nat.mul_pos (by decide : 0 < 100) p)
    (D := D) (r := r) (k := samples n C r)
    (by
      intro m le
      calc
        _ ≤ C*(r*m)*(100*Nat.clog 2 n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)
        _ = _ := by unfold samples; ring)
  rw [Fintype.card_fin] at h
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 25*Nat.clog 2 n ≤ 100*Nat.clog 2 n by omega))).trans h

theorem lemma_5_2 (s : Simple G) (hn : 1 < n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r) (b : r ≤ C*D)
    (lower : ∀ v, D ≤ C*deg G v) (upper : ∀ v, deg G v ≤ C*D) :
    2^(25*Nat.clog 2 n) * (exception5 G D C r).card ≤
      (n+1+n^2) * (runs G D C r).card := by
  classical
  have lo : ∀ v, D ≤ C*(hood G v).card :=
    fun v => (lower v).trans (Nat.mul_le_mul_left _ (deg_le _ _))
  have scale : D ≤ C*n := by
    let v : Vertex n := ⟨0,by omega⟩
    have h := (lo v).trans (Nat.mul_le_mul_left C (card_le_univ _))
    rwa [Fintype.card_fin] at h
  have hx := centers_ok G (by simpa using hn) dp cp lo
  rw [Fintype.card_fin] at hx
  let Y := fun w => rowFailures G (between G (centers G D C w)) D r (samples n C r)
  have hy : ∀ w ∈ words (Vertex n) (range D), 2^(25*Nat.clog 2 n)*(Y w).card ≤
      n^2 * (pool G (samples n C r)).card :=
    fun w _ => five_missed hn _ dp cp rp upper
  apply le_trans _ (trials_bound hx hy)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨live,no⟩ := mem_filter.mp hz
  by_contra h
  obtain ⟨a,e⟩ := trials_safe live h
  exact no (five_good s hn scale b live a e)

theorem five_whp (s : Simple G) (hn : 1 < n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r) (b : r ≤ C*D)
    (lower : ∀ v, D ≤ C*deg G v) (upper : ∀ v, deg G v ≤ C*D) :
    (runs G D C r).Nonempty ∧
    n^22 * (exception5 G D C r).card ≤ (runs G D C r).card := by
  refine ⟨runs_live G dp C r,?_⟩
  have ok := lemma_5_2 s hn dp cp rp b lower upper
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1+n^2 by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm (n+1+n^2)]
  exact (Nat.mul_le_mul_right _ (failure_factor hn)).trans ok

theorem low_five (small : D^3 ≤ n) (upper : ∀ v, deg G v ≤ C*D)
    (b : r ≤ C*D) : Spanner G G 5 ∧ D*r*G.card ≤ C^2*n^2 := by
  constructor
  · apply spanner_of_edges Subset.rfl
    exact fun _ h => (Short.edge h).relax (by decide)
  · calc
      _ ≤ D*(C*D)*(n*(C*D)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ b) (input_card upper)
      _ = C^2*n*D^3 := by ring
      _ ≤ C^2*n*n := Nat.mul_le_mul_left _ small
      _ = _ := by ring

end Spanning.Color
