import Estimates
import History
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable
variable {d : Rows n m} {r : ℚ}
open Raw Raw.Binary CorrectedRuntime

def query (d : Rows n m) (r : ℚ) (b : ℕ) (B : Ids m) (e : Fin m)
    (U S : Ids m) :=
  let M := B ∪ (S ∩ U)
  let x := d.testId r b M e
  (if x.1 then (0:ℕ) else 1,x.2)

def vote (d : Rows n m) (r : ℚ) (b : ℕ) (B : Ids m) (e : Fin m)
    (U : Ids m) (x : Fin a → Ids m) :=
  decide (a ≤ 8 * ∑ j, (query d r b B e U (x j)).1)

theorem vote_iff (hd : Represents d G w A b) (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ))
    (he : e ∈ A) {B U : Ids m} (hB : B ⊆ A) (hU : U ⊆ A) (ha : 0 < a)
    (x : Fin a → Ids m) :
    vote d r b B e U x = true ↔ 1/8 ≤ freq G w t B e U x := by
  have heq : ∀ j, (if miss G w t B e (x j ∩ U) then (1:ℝ) else 0) =
      ((query d r b B e U (x j)).1:ℝ) := by
    intro j
    have h := (Rows.testId_spec hd (union_subset hB
      (show x j ∩ U ⊆ A from inter_subset_right.trans hU)) he hr ht).1
    unfold query miss
    dsimp only
    by_cases hc : NativeCovered G w t 0 (B ∪ (x j ∩ U)) e <;> simp [h,hc]
  unfold freq vote
  simp_rw [heq]
  rw [← Nat.cast_sum,decide_eq_true_eq,le_div_iff₀ (by positivity : 0 < (a:ℝ))]
  have hc : ∀ k : ℕ, a ≤ 8*k ↔ (1:ℝ)/8 * a ≤ k := by
    intro k
    rw [show (1:ℝ)/8*a = a/8 by ring,div_le_iff₀ (by norm_num),mul_comm]
    norm_cast
  exact hc _

def choose (d : Rows n m) (r : ℚ) (b f : ℕ) (T : Fin (q+1) → Ids m)
    (e : Fin m) (R : List (Fin m)) (x : Batch m q a) :=
  let bids := fun i => vote d r b (T i) e R.toFinset (x i)
  if quota q f ≤ (univ.filter fun i => bids i = true).card then e::R else R

theorem choose_spec (hd : Represents d G w A b) (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ))
    (hb : Cover G A H q T) (hf : 2*f ≤ q) (ha : 0 < a) (ht' : 1 ≤ t)
    (he : e ∈ A) (hH : e ∉ H) (hs : ∀ j ∈ es, j ∈ A)
    (hist : History G w t f H T es R) (x : Batch m q a) (hx : ¬ bad G w t f T e R.toFinset x) :
    History G w t f H T (e::es) (choose d r b f T e R x) := by
  have hu : R.toFinset ⊆ A := fun j hj => hs _ (hist.sub.subset (List.mem_toFinset.mp hj))
  have hv (i) := vote_iff hd hr ht he ((hb.subset i).trans hb.seed) hu ha (x i)
  have hh (i) : |freq G w t (T i) e R.toFinset (x i) -
      truth G w t f (T i) e R.toFinset| ≤ 1/16 :=
    le_of_not_gt (fun h => hx ⟨i,mem_univ _,h⟩)
  exact decide_step hb hf ht' hist hH _ (fun i hi =>
    CorrectedSampling.accepted_edge_probability ((hv i).mp hi) (hh i)) (fun i hi =>
    (hv i).mpr (CorrectedSampling.accepts_required_edge hi (hh i)))

end LightEFTSpanners.NativeWeighted.Layers.Sampler
