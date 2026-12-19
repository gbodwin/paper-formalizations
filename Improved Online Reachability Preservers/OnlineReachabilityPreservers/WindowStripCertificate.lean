import OnlineReachabilityPreservers.WindowStripProfile
import OnlineReachabilityPreservers.WindowStripLegal

/-! A sufficient condition for failure of arbitrary mass redistribution
on a specified, admissible identity repair. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type} [LinearOrder I] [DecidableEq V] {b n : ℕ} {rows : I → List V}

def Obstruction (c r : ℕ) : Prop :=
  ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ ∃ rows : Fin p → List (Fin n),
    Function.Injective rows ∧ (∀ i, 2 ≤ (rows i).length ∧ (rows i).Nodup) ∧
    n ≤ ∑ i, (rows i).length ∧ p ≤ ∑ i, (rows i).length ∧
    HalfBridgeFree (Before rows) 6 ∧
    (∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y) ∧
    (∀ P z B, ¬ SharedDeparture rows P z B) ∧
    (∑ i, (rows i).length) + (univ.filter fun i => rows i ≠ []).card ≤
      10 * (∑ i, (rows i).length) ∧
    ¬ ∃ target : Fin p → ℕ, (∑ i, (rows i).length) ≤ ∑ i, target i ∧
      ∀ i, HalfSixRowPacking rows i ((∑ j, (rows j).length)/p) c r (target i)

theorem certificate [Fintype I] {c r W m d D K S B M : ℕ}
    (g : Profile c r W m d D K S B)
    (pos : 0 < Fintype.card I) (size : ∀ i, 2 ≤ (rows i).length)
    (nd : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6)
    (lin : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (mass : (∑ i, (rows i).length) = M) (avg : d/4 ≤ M/Fintype.card I)
    (upper : M/Fintype.card I ≤ d)
    (fail : ∀ T : I → ℕ, (∀ i, T i ≤ r*(rows i).length) →
      (∀ i, (rows i).length = W → Realizes rows i m D K → 2*T i < W) →
      (∑ i, T i) < M) : Obstruction c r := by
  obtain ⟨n,dense,⟨e⟩⟩ := Numbering.exists_for rows
  have total := (Fintype.sum_equiv e.label.toEquiv (fun i => (e.paths i).length)
    (fun j => (rows j).length) e.length).trans mass
  have big (i) := (size (e.label i)).trans_eq (e.length i).symm
  have simple := e.simple nd
  have linear := e.linear lin
  have long : Fintype.card I ≤ ∑ i, (e.paths i).length := by
    simpa using sum_le_sum (s := univ) fun i _ => (show 1 ≤ (e.paths i).length from
      le_trans (by decide : 1 ≤ 2) (big i))
  have count := (card_filter_le univ (fun i => e.paths i ≠ [])).trans (by
    simp : (univ : Finset (Fin (Fintype.card I))).card ≤ Fintype.card I)
  have hn : 0 < n := by
    let i := (⟨0,pos⟩ : Fin (Fintype.card I))
    have h := card_le_univ (e.paths i).toFinset
    rw [List.toFinset_card_of_nodup (simple i),Fintype.card_fin] at h
    exact lt_of_lt_of_le (by decide : 0 < 2) ((big i).trans h)
  refine ⟨n,_,hn,pos,e.paths,?_,fun i => ⟨big i,simple i⟩,dense.trans_eq (mass.trans total.symm),
    long,e.free nd ok,linear,e.safe nd safe,by omega,?_⟩
  · intro i j eq
    by_contra ne
    have card : (e.paths i).toFinset.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      have u := List.mem_toFinset.mp hx
      have v := List.mem_toFinset.mp hy
      exact linear ne u (eq ▸ u) v (eq ▸ v)
    rw [List.toFinset_card_of_nodup (simple i)] at card
    have := big i
    omega
  rw [total]
  rintro ⟨target,cover,pack⟩
  let T (i : I) := target (e.label.symm i)
  have eq (i) : T (e.label i) = target i := by simp [T]
  have sum := Fintype.sum_equiv e.label.toEquiv target T (fun i => (eq i).symm)
  apply (fail T ?_ ?_).not_ge (cover.trans_eq sum)
  · intro i
    obtain ⟨j,rfl⟩ := e.label.surjective i
    rw [eq,← e.length]
    exact ceiling (simple j) (pack j)
  intro i len hit
  obtain ⟨j,rfl⟩ := e.label.surjective i
  rw [eq]
  have h := e.profile nd hit
  exact loss g avg upper (simple j) ((e.length j).trans len)
    (fun z a b => (h z a b).1) (fun z a b => (h z a b).2) (pack j)

end OnlineReachabilityPreservers.WindowStrip
