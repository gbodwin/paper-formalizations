import LightEFTSpanners.CorrectedRawGraph
import LightEFTSpanners.CorrectedSeedCuts

/-! Produce the seed and exact records for the controller from validated
rows and a residual LP solver. The solver's specification and cost remain
open. Graph interpretations are used only in the proofs. -/
namespace LightEFTSpanners.Raw
open SimpleGraph LightSpanners SeedRounding
variable {n : ℕ}

abbrev Solver (n : ℕ) := Finset (Key n) → Key n → ℚ

def keys (xs : List (Row n)) := (xs.map Row.key).toFinset

def solveSeed (xs : List (Row n)) (solve : Solver n) :=
  seed (keys xs) solve

def restrictRows (xs : List (Row n)) (E : Finset (Key n)) :=
  xs.filter fun r => decide (r.key ∈ E)

abbrev SeedData (n : ℕ) := Finset (Key n) × ℕ

def seedKeys (xs : List (Row n)) (zSeed : SeedData n) :=
  (restrictRows xs (zSeed).1).map Row.key

theorem restrict_mem {xs : List (Row n)} {E : Finset (Key n)} (hs : E ⊆ keys xs)
    (e : Key n) : e ∈ (restrictRows xs E).map Row.key ↔ e ∈ E := by
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact of_decide_eq_true (List.mem_filter.mp hr).2
  · intro he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hs he))
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,decide_eq_true he⟩)

theorem restrict_valid {xs : List (Row n)} (hv : Valid xs) (E : Finset (Key n)) :
    Valid (restrictRows xs E) := by
  have hl : List.Sublist (restrictRows xs E) xs := List.filter_sublist
  exact ⟨hv.1.sublist (hl.map _), hv.2.1.sublist (hl.map _),
    fun r hr => hv.2.2 r (hl.subset hr)⟩

attribute [local instance] Classical.propDecidable

theorem keys_eq {xs : List (Row n)} (hv : Valid xs) :
    keys xs = (graph xs).edgeFinset := by
  ext e
  rw [mem_edgeFinset,graph_mem hv]
  exact List.mem_toFinset

def oracleOK (xs : List (Row n)) (q : ℕ) (solve : Solver n) : Prop :=
  SolverSpec (keys xs) (cuts (graph xs)) (q+1) (weight xs) solve

def seedOK (xs : List (Row n)) (q : ℕ) (zSeed : SeedData n) : Prop :=
  let Q := edgeGraph zSeed.1
  Q.edgeFinset = zSeed.1 ∧ IsFTConnectivityPreserver (graph xs) Q q ∧
    zSeed.2 ≤ (keys xs).card ∧
    ∀ R, IsFTConnectivityPreserver (graph xs) R q →
      totalWeight Q (realWeight xs) ≤ 2*totalWeight R (realWeight xs)

theorem lp_seedOK {xs : List (Row n)} (hv : Valid xs) {q : ℕ}
    {solve : Solver n} (hs : oracleOK xs q solve) :
    seedOK xs q (solveSeed xs solve) := by
  unfold oracleOK at hs
  rw [keys_eq hv] at hs
  have h := seed_preserver hs (fun e _ => weight_nonneg hv e)
  rw [← keys_eq hv] at h
  exact h

theorem raw_seed_spec {xs : List (Row n)} (hv : Valid xs) {q : ℕ}
    {zSeed : SeedData n} (hs : seedOK xs q zSeed) :
    let Z := zSeed
    let Q := edgeGraph Z.1
    Represents (seedKeys xs zSeed) Q ∧
    IsFTConnectivityPreserver (graph xs) Q q ∧ Z.2 ≤ xs.length ∧
    (∀ R, IsFTConnectivityPreserver (graph xs) R q →
      totalWeight Q (realWeight xs) ≤ 2*totalWeight R (realWeight xs)) ∧
    Schedule (graph xs) Q (realWeight xs) (candidates xs (seedKeys xs zSeed)).1 := by
  obtain ⟨he,hq,hcalls,happrox⟩ := hs
  have hsub : (zSeed).1 ⊆ keys xs := by
    intro e hem
    have a : e ∈ (edgeGraph zSeed.1).edgeFinset := he.symm ▸ hem
    have b := edgeFinset_mono hq.1 a
    rw [keys_eq hv]
    exact b
  have hrep : Represents (seedKeys xs zSeed) (edgeGraph (zSeed).1) := by
    intro e
    rw [seedKeys,restrict_mem hsub,← mem_edgeFinset]
    exact Iff.of_eq (congrArg (fun S => e ∈ S) he.symm)
  have hlen : (keys xs).card ≤ xs.length := by
    simpa only [keys,List.length_map] using (List.toFinset_card_le (xs.map Row.key))
  exact ⟨hrep,hq,hcalls.trans hlen,happrox,schedule hv hrep⟩
end LightEFTSpanners.Raw
