import PathDiscrepancy.WordTrials
import PathDiscrepancy.TrialList

/-! Add graph preprocessing, extraction and palette costs for one
trial. The model charges word operations, equality and membership
probes, seed accesses and scans. Extraction is shared across columns. -/
namespace PathDiscrepancy.Work
open Finset
variable {V : Type*} [DecidableEq V] {ps : List (List V)} {k n : ℕ}

def extractBill (ps : List (List V)) (Y : Finset V) (k : ℕ) :=
  filtering ps k (Y.card+1) Y + (scan ps k (Y.card+1) Y).2 + (Y.card+1)*(Y.card+1)^2

def extractCap (n : ℕ) := (n+1)*((n^2+1)*n) + (n+1)*n^2 + (n+1)*(n+1)^2

theorem extract_limit (hc : Undirected ps.toFinset) (len : ps.length = n^2)
    (U : Finset V) (card : U.card = n)
    (all : ∀ p ∈ ps.toFinset, p.toFinset ⊆ U) (Y : Finset V) (sub : Y ⊆ U)
    (pos : 0 < k) : extractBill ps Y k ≤ extractCap n := by
  have a := scan_probes hc.1 all sub k
  rw [card,len] at a
  have b := (scan_spec (Y := Y) ps pos (Y.card+1) (Nat.lt_succ_self _)).2
  rw [len] at b
  have small := Nat.succ_le_succ ((card_le_card sub).trans_eq card)
  exact Nat.add_le_add (Nat.add_le_add a (b.trans (Nat.mul_le_mul_right _ small)))
    (Nat.mul_le_mul small (Nat.pow_le_pow_left small _))

theorem mono_column (h : k ≤ n) : perColumn k ≤ perColumn n :=
  Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ h)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h) _))

def trialCap (n : ℕ) :=
  n*(n*Search.perPair n) + extractCap n + (n+n^2)*perColumn n

theorem vertex_limit (hc : Undirected ps.toFinset) (len : ps.length = n^2)
    (U : Finset V) (card : U.card = n)
    (all : ∀ p ∈ ps.toFinset, p.toFinset ⊆ U) (Y : Finset V) (sub : Y ⊆ U)
    (pos : 0 < k) (coin : List V ⊕ V → Bool)
    {cost : ℕ} (pre : cost ≤ n*(n*Search.perPair n)) :
    cost + extractBill ps Y k + (∑ x ∈ Y, (vertexBit ps Y k coin x).2) ≤ trialCap n := by
  refine Nat.add_le_add (Nat.add_le_add pre (extract_limit hc len U card all Y sub pos)) ?_
  have sm := (card_le_card sub).trans_eq card
  apply (sum_le_sum (s := Y) (fun x _ => (vertex_charge hc Y pos coin x).trans
    (mono_column sm))).trans
  rw [sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (sm.trans (Nat.le_add_right _ _))

theorem edge_limit (hc : Undirected ps.toFinset) (len : ps.length = n^2)
    (U : Finset V) (card : U.card = n)
    (all : ∀ p ∈ ps.toFinset, p.toFinset ⊆ U) (E : Finset (Sym2 V))
    (sub : E ⊆ Edges.ground ps.toFinset) (pos : 0 < k)
    (coin : List V ⊕ Sym2 V → Bool)
    {cost : ℕ} (pre : cost ≤ n*(n*Search.perPair n)) :
    cost + extractBill ps U k + (∑ x ∈ E, (edgeBit ps U k E coin x).2) ≤ trialCap n := by
  refine Nat.add_le_add (Nat.add_le_add pre (extract_limit hc len U card all U (Subset.refl _) pos)) ?_
  have size := edge_universe all E sub
  rw [card] at size
  apply (sum_le_sum (s := E) (fun x _ => edge_charge hc U pos E coin x)).trans
  rw [sum_const,nsmul_eq_mul,card]
  exact Nat.mul_le_mul_right _ (size.trans (Nat.le_add_left _ _))

end PathDiscrepancy.Work
