import Directed.OnlineCache
namespace Directed.Online
open Finset Adaptive Maker Fair Height Witness

abbrev Tariff (V : Type) := Finset (Pair V) → Finset V → Family V → ℚ → ℕ
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (cmp : ℚ → ℚ → Bool) (rate : Tariff V)

/-- One recursive call, made only after both local draws have returned. -/
def path : ℕ → Finset (Pair V) → Finset V → Family V → ℚ → Runner (Finset V)
  | 0,_,U,_,_ => done U
  | r+1,P,U,w,B =>
    if h : P.Nonempty then
      let e := prepare G cmp P U w B
      tick (rate P U w B) (chain (sample (demand P h)) fun j =>
        let f := Program.metric G (e.1 j.val) j.val.1
        chain (sample (sampler (e.1 j.val) f)) fun t =>
          path r (P.erase j.val) (U \ hit U (e.1 j.val) f t) e.1 e.2)
    else done U

def once (L : ℚ) : Runner (Finset V) :=
  let P := initial G L
  path G cmp rate P.card P univ (fun _ _ => 1/L) (1/L)

variable {rate} {r m : ℕ} {L B : ℚ} {w : Family V}

def Limited (rate : Tariff V) (L : ℚ) (m : ℕ) : Prop :=
  ∀ {r B w}, Ready L (r+1) B w → ∀ P U, rate P U w B ≤ m

theorem path_spec (h : Limited rate L m) (v : Ready L r B w) (P : Finset (Pair V)) (U : Finset V) :
    Models (path G cmp rate r P U w B) (loop G cmp r P U w B) (r*m) := by
  induction r generalizing P U w B with
  | zero => exact atom _ _
  | succ r ih =>
    rw [path,loop,Nat.succ_mul,Nat.add_comm]
    by_cases live : P.Nonempty
    · simp only [live,↓reduceDIte,prepare_eq,Maker.draw]
      apply Models.pay _ (h v P U)
      apply observe
      intro j
      apply observe
      intro t
      exact ih (v.step G cmp P U) _ _
    simp only [live,↓reduceDIte]
    exact atom _ _

theorem once_spec (h : Limited rate L m) :
    Models (once G cmp rate L) (tree G cmp L) (Fintype.card V^2*m) := by
  have e := path_spec G cmp h (begin_ready (initial G L) L) (initial G L) univ
  exact ⟨e.same,fun t => (e.bound t).trans (Nat.mul_le_mul_right _ (card_bound _))⟩
end Directed.Online
