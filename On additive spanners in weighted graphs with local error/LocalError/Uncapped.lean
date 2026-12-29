import LocalError.Clique
import LocalError.Plan
import LocalError.Bernoulli

namespace LocalError.Clique
open SimpleGraph Finset Network Bernoulli
variable {V : Type} [Fintype V] [DecidableEq V]

/-- When all vertices are selected as connector endpoints, one
missing edge of budget is enough to force the whole unit clique. -/
theorem fullConnectors {H K : Finset (Sym2 V)} {k : ℕ} (hk : 1 ≤ k)
    (hv : (unit V).Valid K)
    (bridges : ∀ x y, (unit V).Bridges H K x y k) :
    K = full V := by
  apply forced (ε := 0) zero_lt_one
  refine ⟨hv,?_⟩
  rintro ⟨x,y⟩ _ p _
  change (unit V).G.Walk x y at p
  rw [zero_mul,add_zero]
  by_cases e : x = y
  · subst y
    exact (Network.refl x).weaken (cost_nonneg _)
  have adj : (unit V).G.Adj x y := (top_adj _ _).mpr e
  have miss : missing H (Walk.cons adj .nil) ≤ 1 := by
    unfold missing
    exact (List.length_filter_le _ _).trans (by simp)
  apply (bridges x y (.cons adj .nil) (miss.trans hk)).weaken
  rw [cost_cons,cost_nil,add_zero]
  change (1 : ℝ) ≤ (unit V).cost p
  cases p with
  | nil => exact (e rfl).elim
  | cons a q =>
    rw [cost_cons]
    exact le_add_of_nonneg_right (cost_nonneg q)

/-- No absolute coefficient in front of r^7 works on every outcome
at n=r^5 and d=r^2 in the version without a size filter. -/
theorem tooMany (C r : ℕ) (hr : 2*C+3 ≤ r) :
    C*r^7 < (full (Fin (r^5))).card := by
  rw [full,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  have hp : 0 < r := by omega
  have h1 : r ≤ r^2 := Nat.le_self_pow (by decide) r
  have h2 : 2*C+1 < r^3 := by
    have : r ≤ r^3 := Nat.le_self_pow (by decide) r
    omega
  have h3 : 2*C*r^2+1 < r^5 := by
    have ht := Nat.mul_lt_mul_of_pos_right h2 (show 0 < r^2 by positivity)
    rw [add_mul,one_mul,show r^3*r^2 = r^5 by ring] at ht
    omega
  have h4 := Nat.mul_lt_mul_of_pos_left (show 2*C*r^2 < r^5-1 by omega)
    (show 0 < r^5 by positivity)
  rw [← twice_choose,show r^5*(2*C*r^2) = 2*(C*r^7) by ring] at h4
  omega

/-- Exact positive count of bad raw labelings for the second sample.
Every valid seed admits the requested connector purchases and every
legal output on each of these labelings exceeds the proposed size. -/
theorem uncapped (C r : ℕ) (hr : 2*C+3 ≤ r) :
    ∃ B : Finset (Fin (r^2)), B.card = 6 ∧
      let S := (univ : Finset (Fin (r^5) → Fin (r^2))).filter
        (fun f => (univ : Finset (Fin (r^5))) ⊆ roots B f)
      S.card = 6^(r^5) ∧ 0 < S.card ∧
      ∀ f ∈ S, ∀ H, (unit (Fin (r^5))).Valid H →
        let Legal := fun K => (unit (Fin (r^5))).Valid K ∧ H ⊆ K ∧
          ∀ x ∈ roots B f, ∀ y ∈ roots B f, (unit (Fin (r^5))).Bridges H K x y r
        (∃ K, Legal K) ∧ ∀ K, Legal K → C*r^7 < K.card := by
  have hs : 6 ≤ r^2 := by nlinarith
  obtain ⟨B,_,hb⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (r^2))))
    (n := 6) (by simpa)
  refine ⟨B,hb,?_⟩
  dsimp only
  rw [Bernoulli.count,card_univ,Fintype.card_fin,hb,Nat.sub_self,pow_zero,mul_one]
  refine ⟨rfl,by positivity,?_⟩
  intro f hf H valid
  have hit (x : Fin (r^5)) := (mem_filter.mp hf).2 (mem_univ x)
  obtain ⟨J,hj,_,ok⟩ := (unit (Fin (r^5))).chooseBridges H r (roots B f) (roots B f)
  refine ⟨⟨H ∪ J,valid.union hj,subset_union_left,
    ok _ subset_union_left subset_union_right⟩,?_⟩
  rintro K ⟨vk,_,bk⟩
  rw [fullConnectors (k := r) (by omega) vk (fun x y => bk x (hit x) y (hit y))]
  exact tooMany C r hr
end LocalError.Clique
