import LightEFTSpanners.CorrectedIntegralPrices

/-! Instantiate the one-unit gap decision reduction on original
edge records. The returned zero is the number of exact optimization
calls. Decision and integral flow calls are a different cost. -/
namespace LightEFTSpanners.SeedBudget
open Finset Raw SeedRounding LightSpanners SimpleGraph
variable {n q b : ℕ} {xs : List (Row n)}

def digitsBound (m b : ℕ) := 1+m+b+b*m

theorem integer_bound (hv : Valid xs) (h : Encoded xs b) (e : Key n) :
    integer xs e < 2^(b+b*xs.length) := by
  have hn : (weight xs e).num.toNat < 2^b :=
    by have hh := (encoded_weight hv h e).1; omega
  have hd := (Nat.div_le_self (scale xs) (weight xs e).den).trans (scale_bound h)
  rw [pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hd)
    (Nat.mul_lt_mul_of_pos_right hn (by positivity))

theorem ceiling_digits (hv : Valid xs) (h : Encoded xs b) :
    ceiling (xs.map Row.key) (integer xs) < 2^(digitsBound xs.length b) := by
  have hb : ∑ e ∈ keys xs, integer xs e ≤ ∑ _e ∈ keys xs, 2^(b+b*xs.length) :=
    sum_le_sum fun e _ => (integer_bound hv h e).le
  rw [sum_const,smul_eq_mul] at hb
  have hm : (keys xs).card ≤ xs.length := by
    simpa [keys] using List.toFinset_card_le (xs.map Row.key)
  have hl := hm.trans_lt (Nat.lt_two_pow_self)
  rw [digitsBound,show 1+xs.length+b+b*xs.length = 1+(xs.length+(b+b*xs.length)) by omega,
    pow_add,pow_one,pow_add]
  exact Nat.mul_lt_mul_of_pos_left
    (hb.trans_lt (Nat.mul_lt_mul_of_pos_right hl (by positivity))) (by decide)

def Probes (xs : List (Row n)) (q : ℕ) (test : Probe (Key n)) :=
  Accurate (keys xs) (cuts (graph xs)) (q+1) (integer xs) (xs.length+1) test

def generate (xs : List (Row n)) (q : ℕ) (test : Probe (Key n)) : SeedData n :=
  (SeedBudget.seed (xs.map Row.key) (integer xs) test (fun F => Flow.checkSubset xs F q),0)

attribute [local instance] Classical.propDecidable

theorem generate_spec (hv : Valid xs) {test : Probe (Key n)} (ht : Probes xs q test) :
    seedOK xs q (generate xs q test) := by
  have hp : Progress (keys xs) (cuts (graph xs)) (q+1) := by
    rw [keys_eq hv]
    exact fun _ hf _ hx he hn => HalfSupport.projected_progress hf hx he hn
  have ha : Covers (cuts (graph xs)) (q+1) (keys xs) := by
    rw [keys_eq hv]
    exact covers_of_preserver (self_connectivity_preserver _ _)
  have ho (F) (hF : F ⊆ keys xs) :
      Flow.checkSubset xs F q = true ↔ Covers (cuts (graph xs)) (q+1) F := by
    rw [Flow.subset_equivalence hv F hF]
    exact Reference.feasible_iff hv q F
  have htest : Accurate (keys xs) (cuts (graph xs)) (q+1) (integer xs)
      ((xs.map Row.key).length+1) test := by rw [List.length_map]; exact ht
  let F := (generate xs q test).1
  have h : F ⊆ keys xs ∧ Covers (cuts (graph xs)) (q+1) F ∧
      ∀ R ⊆ keys xs, Covers (cuts (graph xs)) (q+1) R →
        paid (integer xs) F ≤ 2*paid (integer xs) R :=
    SeedBudget.seed_spec (es:=xs.map Row.key) (ok:=fun F => Flow.checkSubset xs F q)
      htest hp ha ho
  rw [keys_eq hv] at h
  have he : (edgeGraph F).edgeFinset = F := by
    ext e
    rw [mem_edgeFinset,mem_edgeGraph]
    exact ⟨And.left,fun m => ⟨m,(graph xs).not_isDiag_of_mem_edgeFinset (h.1 m)⟩⟩
  have hl : edgeGraph F ≤ graph xs := by
    intro a b hab
    exact mem_edgeFinset.mp (h.1 hab.1)
  refine ⟨he,preserver_of_covers hl (he.symm ▸ h.2.1),Nat.zero_le _,?_⟩
  intro R hr
  have hm := compare_real hv (h.2.2 R.edgeFinset (edgeFinset_mono hr.1) (covers_of_preserver hr))
  change totalWeight (edgeGraph F) _ ≤ _
  unfold totalWeight
  rw [he]
  exact hm

end LightEFTSpanners.SeedBudget
