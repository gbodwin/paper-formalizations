import RestorableShortestPaths.LowerOverlay

namespace RestorableShortestPaths.AppendixTree.Lower
open Comb
variable {ds : List ℕ}

def firstLeaf {t : ℕ} (ht : 1 ≤ t) : (f : ℕ) → Leaf (widths t f)
  | 0 => .stop
  | f+1 => .branch ⟨0,pow_pos (by omega : 0<t) _⟩ (firstLeaf ht f)

theorem power_lower (σ B t a χ n m : ℕ) (hB : 1 ≤ B)
    (hχ : χ=σ*B*t^(a+1)) (hn : n ≤ 2*χ) (hm : σ*t^a*χ ≤ m) :
    n^(2*a+1)*σ ≤ (4*B*m)^(a+1) := by
  have key : χ^a*σ=B^a*(σ*t^a)^(a+1) := by
    rw [hχ,mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (a+1) a]
    rw [pow_succ σ a]
    ring
  have hbase : (2*χ)^a*σ ≤ (2*B*(σ*t^a))^(a+1) := by
    rw [mul_pow 2 χ,Nat.mul_assoc,key,←Nat.mul_assoc,←mul_pow,mul_pow (2*B) (σ*t^a)]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by omega)
    omega
  calc
    n^(2*a+1)*σ ≤ (2*χ)^(2*a+1)*σ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    _ = (2*χ)^(a+1)*((2*χ)^a*σ) := by rw [←Nat.mul_assoc,←pow_add]; congr 2; omega
    _ ≤ (2*χ)^(a+1)*(2*B*(σ*t^a))^(a+1) := Nat.mul_le_mul_left _ hbase
    _ = (4*B*(σ*t^a*χ))^(a+1) := by rw [←mul_pow]; congr 1; ring
    _ ≤ (4*B*m)^(a+1) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hm) _

/-- A matching sourcewise lower bound with a fully explicit f-dependent
constant. For any fixed f and positive σ the vertex counts are unbounded
as integer t increases. f=0 also gives the direct bipartite construction.
Raising to the positive power A expresses the paper's fractional exponent
without cancellation or division at a zero endpoint. -/
theorem theorem27_undirected (σ f t : ℕ) (ht : 2 ≤ t) :
    let ds := widths t f
    let A := 2^f
    let χ := σ*(f+1)*t^A
    let n := Fintype.card (Point ds σ χ)
    let G := graph ds σ χ
    let S := sources σ χ (firstLeaf (t := t) (by omega) f)
    χ ≤ n ∧ n ≤ 2*χ ∧ S.card=σ ∧
      ∃ ρ, RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧ SetIndexed G f ρ ∧
        (∀ F, Valid G F → F.length ≤ f → Symmetric (G.without F) (ρ F)) ∧
        let H := graphOf (overlay G ρ f S)
        Preserver G H S Finset.univ f ∧ n^(2*A-1)*σ ≤ (4*(f+1)*(edges H).card)^A := by
  intro ds A χ n G S
  have hval : n=σ*(nodes ds).card+χ := vertices_count
  have hle : σ*(nodes ds).card ≤ χ := by
    simpa [χ,A,Nat.mul_assoc] using Nat.mul_le_mul_left σ (widths_vertices (t := t) (by omega) f)
  have hn : n ≤ 2*χ := by omega
  have seed := firstLeaf (t := t) (show 1 ≤ t by omega) f
  obtain ⟨hS,ρ,hr,hs,hc,hi,hy,hpr,hed⟩ := exact_overlay σ χ seed
  have hlen : ds.length=f := widths_length t f
  change RPTS G ds.length ρ at hr
  change Stable G ds.length ρ at hs
  change FamilyConsistent G ds.length ρ at hc
  change SetIndexed G ds.length ρ at hi
  change ∀ F, Valid G F → F.length ≤ ds.length → Symmetric (G.without F) (ρ F) at hy
  change Preserver G (graphOf (overlay G ρ ds.length S)) S Finset.univ ds.length at hpr
  change σ*ds.prod*χ ≤ (edges (graphOf (overlay G ρ ds.length S))).card at hed
  rw [hlen] at hr hs hc hi hy hpr hed
  refine ⟨by omega,hn,hS,ρ,hr,hs,hc,hi,hy,hpr,?_⟩
  let a := A-1
  have hA : A=a+1 := by have h := Nat.two_pow_pos f; dsimp [A,a]; omega
  have prod : ds.prod=t^a := widths_product t f
  rw [prod] at hed
  have hχ : χ=σ*(f+1)*t^(a+1) := congrArg (fun k => σ*(f+1)*t^k) hA
  have hh := power_lower σ (f+1) t a χ n _ (by omega) hχ hn hed
  rw [hA,show 2*(a+1)-1=2*a+1 by omega]
  exact hh

theorem unbounded_sizes {σ : ℕ} (hs : 1 ≤ σ) (f N : ℕ) :
    ∃ t : ℕ, 2 ≤ t ∧ N ≤ Fintype.card
      (Point (widths t f) σ (σ*(f+1)*t^(2^f))) := by
  let t := max 2 N
  have ht : 2 ≤ t := Nat.le_max_left .. 
  have hn : N ≤ t := Nat.le_max_right .. 
  refine ⟨t,ht,?_⟩
  have hpow := Nat.pow_le_pow_right (show 0<t by omega) (show 1 ≤ 2^f from Nat.two_pow_pos f)
  have hσ : 1 ≤ σ*(f+1) := Nat.mul_pos (by omega) (by omega)
  calc
    N ≤ t := hn
    _ ≤ t^(2^f) := by simpa using hpow
    _ ≤ σ*(f+1)*t^(2^f) := by simpa only [one_mul] using Nat.mul_le_mul_right (t^(2^f)) hσ
    _ ≤ _ := (theorem27_undirected σ f t ht).1

end RestorableShortestPaths.AppendixTree.Lower
