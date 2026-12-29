import VFTEmulators.CheckpointTwentySeven
namespace VFTEmulators.Aggregate
open Finset Live VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {k d f b L j τ : ℕ} {S : Graph V} (D : View B S k)
  {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}
  {P : Sym2 B → Fin k → Finset (Finset V)}
local notation "N" => Fintype.card V
variable [Fintype V] [Fintype B] [PathRule V]
  {X : Input V} {hd : 0 < d} {t : Length.Tape V d k}
local notation "bb" => (32*k*d)
local notation "S0" => (Length.var_span X f bb hd t)

theorem ruleCount {D : View B S0 k}
    (real : var_Realizes X f bb hd t D)
    (pk : 0 < k) (hf : 0 < f) (df : 4*f ≤ d) (pl : 0 < L)
    (hl : N+1 ≤ 2^L) (hn : 0 < N) (bound : quotaBase k L f ≤ τ)
    (width : 32*k*d*Fintype.card B ≤ 2*D.G.card+32*k*d*N)
    (ok : var_Quiet X f bb hd t L) (dense : 16*k*d*N ≤ (S0).card) :
    enough D τ d := by
  have recd := var_liftRecord real
  have simple : ∀ x, s(x,x) ∉ S0 := fun x hx =>
    X.simple x x (Length.var_input X f bb hd t hx) rfl
  have high : 16*k*d*N ≤ D.G.card := dense.trans_eq real.size.symm
  by_cases big : threshold k L ≤ (S0).card
  case neg =>
    exact smallCount D recd pk pl hf hd bound real.loc rfl simple real.size
      (lt_of_not_ge big) hn df width high
  have pr : 0 < 8*L := by positivity
  have sm := fun e (he : e ∈ S0) => ((Length.var_actualRecord X f bb hd t).witness e he).1
  obtain ⟨C,hC,inc,ac,pick⟩ := Inter.select D (Length.var_faults X f bb hd t)
    (fun e _ => real.fault e) sm pk pr pl hf (var_room real.size hl)
  have trueCode := Length.var_honest X f bb hd t inc ac
  have block := var_noLater real inc pick
  let P := var_charges X f bb hd t D C
  have budget : half D P d := by
    intro i
    rw [real.size]
    have test := ok C hC i (trueCode i)
    have a := var_chargeBound D C i
    have v : 2 * (∑ e ∈ D.G, (P e i).card) ≤ 4 * (var_tests X f bb hd t C i).card :=
      Nat.mul_le_mul (by decide) a
    apply le_trans _ (Record.toBudget big test v)
    exact le_of_eq (by ring)
  apply countWith D recd pk hd df width high _ budget
    (rescue D pk pl hf hd bound real.loc rfl simple real.size block)
  intro e _ i U h
  exact (mem_filter.mp h).2

section
variable (X : Input V) (hd : 0 < d)
theorem ruleQuota (pk : 0<k) (hk : k ≤ N) (hf : 0<f) (df : 4*f ≤ d) :
   let b := 32*k*d
   let L := Inter.logN N
   ∃ E : Finset (Length.Tape V d k), 2^(9*L)* E.card ≤ Fintype.card (Length.Tape V d k) ∧
     ∀ t ∉ E, 16*k*d*N ≤ (Length.var_span X f b hd t).card →
        ∀ τ, quotaBase k L f ≤ τ → enough (var_buckets X f b hd t) τ d := by
  intro b L
  have hl : N+1 ≤ 2^L := Nat.le_pow_clog (by decide) _
  have pl : 0 < L := Nat.clog_pos (by decide) (by omega)
  obtain ⟨E,rare,all⟩ := Record.var_simultaneous X b hd hf hl hk
  refine ⟨E,rare,?_⟩
  intro t good dense τ bound
  have ok : var_Quiet X f b hd t L := all t good _ (Dual.graph_order (Length.var_span X f b hd t))
  have real := var_realized X f b hd t
  apply ruleCount real pk hf df pl hl (by omega) bound _ ok dense
  rw [real.size]
  exact bucket_bound b _ (Inter.var_nodup X f b hd t)

theorem ruleLists (pk : 0<k) (hk : k ≤ N) (hf : 0<f) (df : 4*f ≤ d) :
   let b := 32*k*d
   let L := Inter.logN N
   ∃ E : Finset (Length.Tape V d k), 2^(9*L)* E.card ≤ Fintype.card (Length.Tape V d k) ∧
     ∀ t ∉ E, 16*k*d*N ≤ (Length.var_span X f b hd t).card →
        ∀ τ, quotaBase k L f ≤ τ → projected (var_buckets X f b hd t)
          (Length.var_state X f b hd t X.order).1 b τ d := by
  intro b L
  obtain ⟨E,rare,all⟩ := ruleQuota X hd pk hk hf df
  refine ⟨E,rare,?_⟩
  intro t good dense τ bound
  apply projectCount _ (var_realized X f b hd t).loc rfl _ (all t good dense τ bound)
  exact fun x hx => X.simple x x (Length.var_input X f b hd t hx) rfl

end
end
end VFTEmulators.Aggregate
