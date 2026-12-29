import VFTEmulators.FanMass
namespace VFTEmulators.Online
open Finset Node Job
noncomputable section

theorem uniform_at {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (i : I) (a : A) :
    Fintype.card A * (univ.filter fun c : I → A => c i = a).card = Fintype.card (I → A) := by
  let S := fun z => univ.filter fun c : I → A => c i = z
  have same : ∀ z, (S z).card = (S a).card := by
    intro z
    let f := fun c : I → A => Equiv.swap z a ∘ c
    have undo : ∀ x, f (f x) = x := by intro x; funext j; simp [f]
    apply card_bij' (fun c _ => f c) (fun c _ => f c)
    · intro x hx
      simp [S] at hx
      simp [S,f,hx]
    · intro x hx
      simp [S] at hx
      simp [S,f,hx]
    · exact fun x _ => undo x
    exact fun x _ => undo x
  have eq := sum_card_fiberwise_eq_card_filter (s := univ) (t := univ)
    (fun c : I → A => c i)
  change _ * (S a).card = _
  have h : ∑ z, (S z).card = Fintype.card (I → A) := by simpa [S] using eq
  rw [← h,sum_congr rfl (fun z _ => same z),sum_const,card_univ,Nat.nsmul_eq_mul]

variable {m d A : ℕ}

theorem hit_mean (m : ℕ) (hd : 0 < d) :
    d^2 * ∑ c : Tape m d, (hits c).card = m * Fintype.card (Tape m d) := by
  let z : Fin (d^2) := ⟨0,by positivity⟩
  have one (i : Fin m) :
      d^2 * (univ.filter fun c : Tape m d => (c (bridge,leaf i,t)).val = 0).card =
      Fintype.card (Tape m d) := by
    have eq := uniform_at (show Job m × Node m × Node m from (bridge,leaf i,t)) z
    rw [Fintype.card_fin] at eq
    simpa only [Fin.ext_iff,z] using eq
  simp only [hits,card_filter]
  rw [sum_comm,Finset.mul_sum]
  simp only [← card_filter,one,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

open scoped Classical in
def obey (m d A : ℕ) :=
  univ.filter fun c : Tape m d => (plan m).Good (record c) A

/-- A bound in the opposite direction from Lemma 2.3, under the printed
freedom to choose a forcing witness. The sample space contains every coin. -/
theorem reverse_tail (hd : 0 < d) (hm : 0 < m) (small : 2*A ≤ m) :
    d^2 * (obey m d A).card ≤ 2*Fintype.card (Tape m d) := by
  classical
  have le : (obey m d A).card * m ≤ 2 * ∑ c : Tape m d, (hits c).card := by
    have per : ∀ c ∈ obey m d A, m ≤ 2*(hits c).card := by
      intro c hc
      have ok : (plan m).mass (record c) test ≤ A := (mem_filter.mp hc).2 test trivial
      have b := mass_lower c
      omega
    have h := sum_le_sum per
    rw [sum_const,Nat.nsmul_eq_mul,← Finset.mul_sum] at h
    exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = d^2 * ((obey m d A).card * m) := mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ le
    _ = _ := by rw [mul_left_comm,hit_mean m hd]; ring

def branches (q : ℕ) := 4*q^3-6

theorem scale_exact {q : ℕ} (hq : 2 ≤ q) :
    Fintype.card (Node (branches q)) = 4*q^3 ∧
    (2*q)^3 = 2 * Fintype.card (Node (branches q)) := by
  have ge := Nat.pow_le_pow_left hq 3
  rw [node_count,branches,Nat.sub_add_cancel (by omega)]
  exact ⟨rfl,by ring⟩

theorem lemma_2_3_failure {q : ℕ} (hq : 2 ≤ q) :
    let m := branches q
    let n := Fintype.card (Node m)
    let d := 2*q
    n = 4*q^3 ∧ d^3 = 2*n ∧
    (∀ c : Tape m d, (plan m).Legal (record c) c 2) ∧
    d^2 * (obey m d (q^3)).card ≤ 2 * Fintype.card (Tape m d) := by
  have ge := Nat.pow_le_pow_left hq 3
  exact ⟨(scale_exact hq).1,(scale_exact hq).2,legal,
    reverse_tail (by omega) (by unfold branches; omega) (by unfold branches; omega)⟩

end
end VFTEmulators.Online
