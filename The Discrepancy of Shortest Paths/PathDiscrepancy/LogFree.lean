import PathDiscrepancy.DenseRound
import PathDiscrepancy.ColorWork
import PathDiscrepancy.Consistency

/-! Table 1, p. 5. The logarithm-free general undirected edge upper
bound. The argument also applies separately to each restriction. -/
namespace PathDiscrepancy.Entropy
open Finset Packing Ordered
universe u
variable {V : Type u} [DecidableEq V] {P : Finset (List V)} {U : Finset V} {B : ℕ}

theorem power_cover {n : ℕ} (pos : 0 < n) : ∃ k : ℕ, n ≤ 256^k ∧ 256^k ≤ 256*n := by
  change 1 ≤ n at pos
  induction n, pos using Nat.le_induction with
  | base => exact ⟨0,by decide,by decide⟩
  | succ n pos ih =>
    obtain ⟨k,a,b⟩ := ih
    by_cases more : n < 256^k
    · exact ⟨k,more,by omega⟩
    exact ⟨k+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩

def coefficient (B : ℕ) := (2*factor (24*B))^4 * 256

theorem fourth (ext : Rule.{u} B) (sub : ∀ p ∈ P, p.toFinset ⊆ U)
    (nd : ∀ p ∈ P, p.Nodup) (comp : ∀ p ∈ P, ∀ q ∈ P, Compatible p q)
    (A : Finset (Sym2 V)) (real : A ⊆ Edges.ground P) :
    ∃ c : Sym2 V → Bool, ∀ p ∈ P, (linearAnswer A (Edges.row p) c).natAbs^4 ≤
      coefficient B * U.card := by
  have cnt := Work.edge_universe sub A real
  by_cases pos : 0 < U.card
  · obtain ⟨k,lo,hi⟩ := power_cover pos
    have large : 24*B ≤ 256^(24*B) := (Nat.lt_two_pow_self.le).trans
      (Nat.pow_le_pow_left (by decide) _)
    have size : A.card ≤ 256^(k+k) := by
      rw [pow_add,← pow_two]
      exact cnt.trans (Nat.pow_le_pow_left lo 2)
    obtain ⟨c,h⟩ := big_rows ext sub nd comp large lo k le_rfl A size
    refine ⟨c,fun p hp => ?_⟩
    calc
      _ ≤ (2*factor (24*B)*4^k)^4 :=
        Nat.pow_le_pow_left ((h p hp).trans (Nat.sub_le _ _)) _
      _ = (2*factor (24*B))^4 * 256^k := by
        rw [mul_pow,← pow_mul,mul_comm k,pow_mul 4 4]
        rfl
      _ ≤ _ := by rw [coefficient,mul_assoc]; exact Nat.mul_le_mul_left _ hi
  have z : U.card = 0 := by omega
  have empty : A = ∅ := by simpa [z] using cnt
  exact ⟨fun _ => true,fun _ _ => by simp [empty,linearAnswer]⟩

variable [Fintype V] {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {a : V → V → Prop} {w : V → V → R}

theorem table_one (ext : Rule.{u} B)
    (sym : ∀ x y, a x y → a y x) (ws : ∀ x y, w x y = w y x)
    (nn : NoNegative a w) (T : V → V → List V)
    (unique : ∀ x y, uniqueSimple a w x y (T x y)) :
    ∃ c : Sym2 V → Bool, ∀ x y,
      (∑ e ∈ Edges.row (T x y), sign (c e)).natAbs^4 ≤ coefficient B * Fintype.card V := by
  obtain ⟨d,hd⟩ := resolve nn
  have geo : ∀ p ∈ pathSet T, Geodesic a d p := by
    intro p hp
    obtain ⟨x,y,rfl⟩ := (pathSet_iff _ _).mp hp
    obtain ⟨q,hq⟩ := hd.exists_path (s := x) (t := y) ⟨_,(unique x y).1⟩
    rw [← (hd.shortest nn hq).eq_of_unique (unique x y)]
    exact hd.geodesic hq
  obtain ⟨c,hc⟩ := fourth ext (P := pathSet T) (U := univ) (fun _ _ => subset_univ _)
    (fun p h => (geo p h).simple)
    (fun _ h _ k => symmetric_match (geo _ h) (geo _ k) sym (hd.sym ws))
    _ (Subset.refl _)
  refine ⟨c,fun x y => ?_⟩
  have m := (pathSet_iff T (T x y)).mpr ⟨x,y,rfl⟩
  have inc : Edges.row (T x y) ⊆ Edges.ground (pathSet T) := subset_biUnion_of_mem Edges.row m
  simpa only [linearAnswer_eq,inter_eq_right.mpr inc,card_univ] using hc _ m

end PathDiscrepancy.Entropy
