import MLWAS.ShortPay
namespace MLWAS.Continuous.Cube
open Finset
noncomputable section
open scoped Classical
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {draw : Fin N → Sym2 V}
def trips (G : Continuous.Graph V) :=
  (demandsReach G univ).attach.image (demandTrip G univ)

theorem trip_count (G : Continuous.Graph V) :
    (trips G).card ≤ Fintype.card V * Fintype.card V := by
  apply card_image_le.trans
  rw [card_attach]
  exact (card_le_univ _).trans (by simp)

theorem trip_mem (D : Trip G) : D ∈ trips G := by
  let e : ↥(demandsReach G univ) := ⟨(D.x,D.y),mem_filter.mpr ⟨mem_univ _,_,D.path⟩⟩
  have eq' := le_antisymm ((demandTrip G univ e).shortest _ D.path)
    (D.shortest _ (demandTrip G univ e).path)
  have same : ∀ a b : Trip G, a.x = b.x → a.y = b.y → a.len = b.len → a = b := by
    intro a b; cases a; cases b; grind
  exact mem_image.mpr ⟨e,mem_attach ..,same _ _ rfl rfl eq'⟩

local instance : Fintype (Sym2 V) := Fintype.ofSurjective (fun p : V × V => s(p.1,p.2)) (by
  intro e; induction e using Sym2.ind with | _ a b => exact ⟨(a,b),rfl⟩)

def alphabet (V : Type) [Fintype V] :=
  bits (2*(Fintype.card V*Fintype.card V+1)*(2*(Fintype.card (Sym2 V)+1)))

def samples (V : Type) [Fintype V] (k g : ℕ) := 2*(8*g)*(alphabet V*(k*k))

def failures (G : Continuous.Graph V) (draw : Fin N → Sym2 V) (k g : ℕ) :=
  (trips G).biUnion fun D =>
    (smallSets (Sym2 V) (k*k)).biUnion fun T =>
      let U := cuts G (short D k) D.x T
      if N ≤ 8*g*hits draw U then avoids draw (samples V k g) U else ∅

theorem count_bad (hn : 0 < N) (hk : 0 < k) (G : Continuous.Graph V)
    (draw : Fin N → Sym2 V) (g : ℕ) :
    (failures G draw k g).card * 2 ≤ N^samples V k g := by
  unfold failures
  apply union_bound
  intro D _
  apply union_bound
  intro T _
  try dsimp only
  split
  next heavy =>
    let U := cuts G (short D k) D.x T
    have a : 2*(trips G).card * (smallSets (Sym2 V) (k*k)).card ≤ 2^(alphabet V*(k*k)) := by
      have l : 2*(trips G).card ≤ (2*(Fintype.card V * Fintype.card V+1))^(k*k) := by
        apply (Nat.mul_le_mul_left 2 ((trip_count G).trans (Nat.le_succ _))).trans
        simpa using Nat.pow_le_pow_right (show 0 < 2*(Fintype.card V*Fintype.card V+1) by positivity)
          (show 1 ≤ k*k by exact Nat.mul_pos hk hk)
      apply (Nat.mul_le_mul l (small_count ..)).trans
      rw [← mul_pow,pow_mul 2]
      exact Nat.pow_le_pow_left (pow_bits _).le _
    have b := avoid_card draw (samples V k g) U
    rw [Fintype.card_fin] at b
    apply (Nat.mul_le_mul b a).trans
    simpa only [mul_one,samples] using repeat_bound (b := alphabet V*(k*k))
      (hits_le draw U) (k := 1) (h := 8*g) (by simpa [U] using heavy) (by decide) hn
  next => simp

theorem light {g : ℕ} (w : Fin (samples V k g) → Fin N)
    (ok : w ∉ failures G draw k g) (sm : (short D k).card ≤ k*k) :
    8*g*hits draw (block (imageOf draw w) D k) < N := by
  by_contra! high
  apply ok
  let T := cert G (imageOf draw w) (short D k) D.x
  refine mem_biUnion.mpr ⟨D,trip_mem _,mem_biUnion.mpr ⟨T,small_mem
    ((cert_size ..).trans sm),?_⟩⟩
  try dsimp only
  change N ≤ 8*g*hits draw (cuts G (short D k) D.x T) at high
  rw [ite_eq_left high]
  exact in_avoid _ _ _ (avoids_cert ..)

end
end MLWAS.Continuous.Cube

