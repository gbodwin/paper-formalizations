import OnlineReachabilityPreservers.PineLaw

/-! One law for every subset size and a restriction lemma for cover certificates. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J]
variable {U S : Finset V} {F : Finset (Finset V)} {t : J → Finset V}
variable {w : J → ℝ} {x : V → ℝ}


def Spread (U : Finset V) (F : Finset (Finset V)) (L : ℝ) :=
  ∀ D, Aim F D → ∀ r : ℝ, 0 ≤ r → r ≤ 1 → L < U.card*r →
    ∃ μ : ↥F → ℝ, (∀ e, 0 ≤ μ e) ∧ ∑ e, μ e = 1 ∧ ∀ s : Finset V,
      (U.card*r-L)*(∑ e, μ e * part e.val (D e.val) s) ≤ r^s.card

theorem all_sizes {L : ℝ} (sub : ∀ e ∈ F, e ⊆ U) (bad : ¬ Wide U F L) :
    Spread U F L := by
  intro D aim r lo hi h
  let tag (s : ↥U.powerset) := s.val
  have inside (s) : tag s ⊆ U := mem_powerset.mp s.property
  have big : L < ∑ _v ∈ U, r := by simpa using h
  obtain ⟨μ,p,one,ctrl⟩ := law bad aim inside (x := fun _ => r) (fun _ _ => ⟨lo,hi⟩) big
  refine ⟨μ,p,one,fun s => ?_⟩
  by_cases on : s ⊆ U
  · simpa [tag] using ctrl ⟨s,mem_powerset.mpr on⟩
  have none (e : ↥F) : ¬ s ⊆ e.val := fun hit => on (hit.trans (sub _ e.property))
  simpa [part,none] using pow_nonneg lo s.card

def Test (F : Finset (Finset V)) (M : ℕ) :=
  ∃ (T : Finset (Finset V)) (c : Finset V → ℝ) (r : ℝ), 0 ≤ r ∧ r ≤ 1 ∧
    (∀ s ∈ T, 0 ≤ c s) ∧
    (∀ e ∈ F, ∃ v ∈ e, 1 ≤ ∑ s ∈ T, if s ⊆ e ∧ v ∈ s then c s else 0) ∧
    61*M + 120*(∑ s ∈ T, c s*r^s.card) ≤ 100*(M:ℝ)*r

theorem restricted {G : Finset (Finset V)} {M : ℕ}
    (test : Test F M) (small : G ⊆ F) (inside : ∀ e ∈ G, e ⊆ U)
    (many : 5*M ≤ 6*U.card) : Wide U G (61*(M:ℝ)/120) := by
  obtain ⟨T,c,r,lo,hi,pos,ok,amt⟩ := test
  let B := T.filter (· ⊆ U)
  let s (j : ↥B) := j.val
  let a (j : ↥B) := c j.val
  have sub (j) : s j ⊆ U := (mem_filter.mp j.property).2
  have pw (j) : 0 ≤ a j := pos _ (mem_filter.mp j.property).1
  have good : Covers G s a := by
    intro e he
    obtain ⟨v,on,pay⟩ := ok _ (small he)
    refine ⟨v,on,pay.trans_eq ?_⟩
    unfold loadAt a s
    rw [sum_coe_sort B (fun z => if z ⊆ e ∧ v ∈ z then c z else 0)]
    refine (sum_subset (filter_subset ..) ?_).symm
    intro z hz miss
    apply ite_eq_right
    exact fun h => miss (mem_filter.mpr ⟨hz,h.1.trans (inside _ he)⟩)
  obtain ⟨S,subS,gainS,free⟩ := extract (x := fun _ => r) sub (fun _ _ => ⟨lo,hi⟩) pw good
  refine ⟨S,subS,le_trans ?_ gainS,free⟩
  simp only [gain,sum_const,nsmul_eq_mul,prod_const,a,s]
  rw [sum_coe_sort B (fun z => c z*r^z.card)]
  have less : ∑ z ∈ B, c z*r^z.card ≤ ∑ z ∈ T, c z*r^z.card :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun z m _ => mul_nonneg (pos z m) (pow_nonneg lo _))
  have num : 5*(M:ℝ) ≤ 6*U.card := by exact_mod_cast many
  linarith only [less,amt,mul_le_mul_of_nonneg_right num lo]

end
end OnlineReachabilityPreservers.Pine
