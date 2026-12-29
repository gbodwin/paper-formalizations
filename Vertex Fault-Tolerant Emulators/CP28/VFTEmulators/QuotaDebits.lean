import VFTEmulators.QuotaPairs
namespace VFTEmulators.Aggregate
open Finset Live VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {k d f b L j τ : ℕ} {S : Graph V} (D : View B S k)
  {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}
  {P : Sym2 B → Fin k → Finset (Finset V)}
local notation "N" => Fintype.card V

variable [Fintype V] [Fintype B]
def pieces (P : Sym2 B → Fin k → Finset (Finset V)) (τ j : ℕ) :=
  (fullPairs D τ j).biUnion fun uv =>
    (univ : Finset (Fin (k+1))).biUnion fun u =>
      if u.val % 2 = 0 then group D (Record.clearOf D.π P) u.val (j+1) uv ∅ else ∅
def extras (P : Sym2 B → Fin k → Finset (Finset V)) (τ : ℕ)
    (e : Sym2 B) (i : Fin k) : Finset (Finset V) :=
  if i.val = 0 then ∅ else
    (((pieces D P τ i.val).filter fun p => time D p = D.rank e).image (support D.π)).filter
      fun U => U.card = 2+i.val
def combined (P : Sym2 B → Fin k → Finset (Finset V)) (τ : ℕ)
    (e : Sym2 B) (i : Fin k) := P e i ∪ extras D P τ e i

theorem bill (i : Fin k) :
    (∑ e ∈ D.G, (extras D P τ e i).card) ≤ (pieces D P τ i.val).card := by
  by_cases z : i.val = 0
  · simp [extras,z]
  let F := pieces D P τ i.val
  have h := sum_card_fiberwise_eq_card_filter F (D.G.image D.rank) (time D)
  rw [sum_image D.inj] at h
  apply le_trans _ (h.le.trans (card_filter_le ..))
  apply sum_le_sum
  intro e _
  rw [extras,ite_eq_right z]
  exact (card_filter_le ..).trans card_image_le

theorem sparsePieces {R : ℕ} (pk : 0 < k) (pr : 0 < R) (pl : 0 < L) (hf : 0 < f)
    (block : Barrier D (Record.clearOf D.π P) f R L) (τ j : ℕ) :
    (pieces D P τ j).card ≤ (fullPairs D τ j).card *
      ((k+1)*(2*((Inter.scale k R L)^(j+1)*f^((j+1)/2)))) := by
  let M := 2*((Inter.scale k R L)^(j+1)*f^((j+1)/2))
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro uv _
  apply card_biUnion_le.trans
  change _ ≤ (k+1)*M
  rw [show (k+1)*M = ∑ _i : Fin (k+1), M by simp]
  apply sum_le_sum
  intro u _
  split_ifs with z
  · have shift : (u.val+(j+1))/2-u.val/2 = (j+1)/2 := by omega
    simpa [M,density,Q,shift] using
      overlap D pk pr pl hf block (j+1) u.val uv ∅
  simp

theorem sizes (τ : ℕ) (nodes : ∀ e ∈ D.G, ∀ i, ∀ U ∈ P e i, U.card = 2+i.val) :
    ∀ e ∈ D.G, ∀ i, ∀ U ∈ combined D P τ e i, U.card = 2+i.val := by
  intro e he i U h
  rcases mem_union.mp h with a|a
  · exact nodes e he i U a
  unfold extras at a;split at a
  · simp at a
  exact (mem_filter.mp a).2

end
end VFTEmulators.Aggregate
