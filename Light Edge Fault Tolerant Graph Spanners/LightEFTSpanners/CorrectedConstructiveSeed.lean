import LightEFTSpanners.CorrectedMatrixMagnitude

/-! Seed computation on the original records. All approximate
decisions, integral preserver tests and budget searches are internal. -/
namespace LightEFTSpanners.SeedMatrix
open Raw SeedBudget SeedRounding SimpleGraph
variable {n : ℕ}

theorem accurate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (E : Finset (Key n)) (w : Key n → ℕ) (H : ℕ) :
    Accurate E (cuts G) k w H (probe G k E w H) := by
  constructor
  · intro F hf e _ _ T h
    exact probe_complete_of_narrow (matrix_bound hf) h
  · intro F _ e _ _ T h
    exact probe_sound h

def query (xs : List (Row n)) (q : ℕ) : Probe (Key n) :=
  probe (ExecutableVoting.graph (keys xs)) (q+1) (keys xs) (integer xs) (xs.length+1)

def compute (xs : List (Row n)) (q : ℕ) : SeedData n :=
  generate xs q (query xs q)

theorem query_spec (xs : List (Row n)) (q : ℕ) : Probes xs q (query xs q) :=
  accurate (ExecutableVoting.graph (keys xs)) (q+1) (keys xs) (integer xs) (xs.length+1)

theorem compute_spec {xs : List (Row n)} (hv : Valid xs) (q : ℕ) :
    seedOK xs q (compute xs q) :=
  generate_spec hv (query_spec xs q)

end LightEFTSpanners.SeedMatrix
