import OnlineReachabilityPreservers.WideCut

/-! A full-exclusion witness at the four original caps for every
exact pair in a rectangle of row ratio four. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Wide
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k X M q v : ℕ}


def Box (n p k X : ℕ) : Prop :=
  ∀ v t : ℕ, n ≤ v → 32*v ≤ 33*n → p ≤ t → t ≤ 4*p → FullFrozenAt v t k X

theorem descent {Z : ℕ} (three : 3 ≤ k) (hp : 0 < p) (fit : 4*p ≤ n)
    (large : 40*n ≤ X) (seed : Fin p → List (Fin n)) (simple : ∀ i, (seed i).Nodup)
    (legal : BridgeFree (Before seed) k) (rich : 8*(n+p) < ∑ i, (seed i).length)
    (floor : 1024*n^2*X^4 ≤ Z) (score : Z*p^2 ≤ (∑ i, (seed i).length)^7) :
    ∃ q ≤ p, 0 < q ∧ Box n q k X ∧
      ∃ rows : Fin q → List (Fin n), (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
        Z*q^2 ≤ (∑ i, (rows i).length)^7 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have hn : 0 < n := by omega
    let A := ∑ i, (seed i).length
    have cube : A^3 ≤ 1024*(n*p)^2 :=
      (half_three_mass_cubic_or_linear seed simple legal.halfFree three).resolve_left rich.not_ge
    have mass : X ≤ A := by
      apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 1024*(n*p)^2 by positivity)
      calc
        _ = 1024*n^2*X^4*p^2 := by ring
        _ ≤ A^7 := (Nat.mul_le_mul_right _ floor).trans score
        _ = A^3*A^4 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ cube
    by_cases all : Box n p k X
    · exact ⟨p,le_rfl,hp,all,seed,simple,legal,score⟩
    unfold Box at all
    push Not at all
    obtain ⟨v,t,hv,upper,ht,near,bad⟩ := all
    obtain ⟨out,nd,ad,eq⟩ := exists_disjoint_copies_with_budgets (half := false) (k := k) (t := 1)
      seed simple legal (by simpa using hv : 1*n ≤ v) (by simpa using ht : 1*p ≤ t)
    rw [one_mul] at eq
    have pt : 0 < t := by omega
    have pv : 0 < v := by omega
    obtain ⟨paths,dist,valid',ok',top',dense⟩ :=
      indexed_maximum_literal_of_le false (k := k) (by omega) pt (show t ≤ v by omega)
    let H := ∑ i, (paths i).length
    have compare : A ≤ H := eq.symm.trans_le (top' out nd ad)
    have high' := score.trans (Nat.pow_le_pow_left compare 7)
    have lower : X ≤ H := mass.trans compare
    have sp := fun i => (valid' i).2
    have loss : 7*H < 15*listLengthExcess paths (4*H/t) := by
      by_contra! small
      obtain ⟨u,hu,a,ha,clean,inj,ne,cleanSimple,legal',keep,under,caps⟩ :=
        regularization_list_frozen_distinct_of_indexed (half := false) (k := k) (retention := 104)
          paths dist (fun i => (valid' i).1) sp ok' (by omega) pv pt dense (by decide)
          (fun long => regularization_list_frozen_of_small_length_excess
            (half := false) (k := k) paths sp ok' (by simp) pv pt dense long small)
      exact bad ⟨paths,dist,valid',ok',top',lower,u,hu,a,ha,clean,inj,
        fun i => ⟨ne i,cleanSimple i⟩,legal',keep,under,caps⟩
    obtain ⟨a,fewer,pa,part,partSimple,partOK,rich',gain⟩ :=
      shrink near upper pt (by omega) paths sp (k := k) ok' rfl (large.trans lower) loss
    have next : Z*a^2 ≤ (∑ i, (part i).length)^7 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
      calc
        _ = (Z*p^2)*a^2 := by ring
        _ ≤ H^7*a^2 := Nat.mul_le_mul_right _ high'
        _ ≤ _ := gain.le
    exact (ih a fewer pa (by omega) part partSimple partOK rich' next).imp
      fun _ h => ⟨h.1.trans fewer.le,h.2⟩

end OnlineReachabilityPreservers.Wide
