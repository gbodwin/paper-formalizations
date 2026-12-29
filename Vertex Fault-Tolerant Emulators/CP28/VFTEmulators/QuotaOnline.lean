import VFTEmulators.QuotaLight
namespace VFTEmulators.Aggregate
open Finset Live VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {k d f b L j τ : ℕ} {S : Graph V} (D : View B S k)
  {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}
  {P : Sym2 B → Fin k → Finset (Finset V)}
local notation "N" => Fintype.card V
variable [Fintype V] [Fintype B]
  {X : Input V} {hd : 0 < d} {t : Length.Tape V d k}
local notation "bb" => (32*k*d)
local notation "S0" => (Length.span X f bb hd t)

theorem onlineCount {D : View B S0 k}
    (real : Realizes X f bb hd t D)
    (pk : 0 < k) (hf : 0 < f) (df : 4*f ≤ d) (pl : 0 < L)
    (hl : N+1 ≤ 2^L) (hn : 0 < N) (bound : quotaBase k L f ≤ τ)
    (width : 32*k*d*Fintype.card B ≤ 2*D.G.card+32*k*d*N)
    (ok : Quiet X f bb hd t L) (dense : 16*k*d*N ≤ (S0).card) :
    enough D τ d := by
  have recd := liftRecord real
  have simple : ∀ x, s(x,x) ∉ S0 := fun x hx =>
    X.simple x x (Length.input X f bb hd t hx) rfl
  have high : 16*k*d*N ≤ D.G.card := dense.trans_eq real.size.symm
  by_cases big : threshold k L ≤ (S0).card
  case neg =>
    exact smallCount D recd pk pl hf hd bound real.loc rfl simple real.size
      (lt_of_not_ge big) hn df width high
  have pr : 0 < 8*L := by positivity
  have sm := fun e (he : e ∈ S0) => ((Length.actualRecord X f bb hd t).witness e he).1
  obtain ⟨C,hC,inc,ac,pick⟩ := Inter.select D (Length.faults X f bb hd t)
    (fun e _ => real.fault e) sm pk pr pl hf (room real.size hl)
  have trueCode := Length.honest X f bb hd t inc ac
  have block := noLater real inc pick
  let P := charges X f bb hd t D C
  have budget : half D P d := by
    intro i
    rw [real.size]
    have test := ok C hC i (trueCode i)
    have a := chargeBound D C i
    have v : 2 * (∑ e ∈ D.G, (P e i).card) ≤ 4 * (tests X f bb hd t C i).card :=
      Nat.mul_le_mul (by decide) a
    apply le_trans _ (Record.toBudget big test v)
    exact le_of_eq (by ring)
  apply countWith D recd pk hd df width high _ budget
    (rescue D pk pl hf hd bound real.loc rfl simple real.size block)
  intro e _ i U h
  exact (mem_filter.mp h).2

end
end VFTEmulators.Aggregate
