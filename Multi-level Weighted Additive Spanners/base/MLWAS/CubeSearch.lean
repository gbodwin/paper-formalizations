import MLWAS.CubeTrial
namespace MLWAS.Continuous.Cube
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)

variable [Fintype V] {w : Weights V} {g : ℕ} {p : Size V}


def trial (G : Graph V) (p : Size V) (S : Finset V) (g : ℕ) (w : Weights V)
    (u : Fin (samples V p.k g) → Fin (mass G w)) :=
  finish G (imageOf (pick G w) u) S p w g
variable {t : ℕ}
/-- Retries leave the state unchanged and are omitted from the transcript. -/
inductive Trace (G : Graph V) (S : Finset V) (p : Size V) (g : ℕ) : ℕ → Weights V → Prop
  | start : Trace G S p g 0 (fun _ => 1)
  | step {w : Weights V} {t : ℕ} {D : Trip G}
    (prev : Trace G S p g t w) (lt : t < cap G g)
    (u : Fin (samples V p.k g) → Fin (mass G w)) :
    D.x ∈ S → D.y ∈ S → Miss (trial G p S g w u) D →
    LowCost p w g (imageOf (pick G w) u) D →
    Trace G S p g (t+1) (boost p w (imageOf (pick G w) u) D)

theorem updates_of_trace (h : Trace G S p g t w) : Updates p G S g t w := by
  induction h with
  | start => exact .start
  | step _ _ _ a b m low ih => exact .step ih a b (miss_base m) low

def Won (G : Graph V) (S : Finset V) (p : Size V) (g : ℕ) (H : Edges V) :=
  ∃ t < cap G g, ∃ w, Trace G S p g t w ∧
    ∃ u : Fin (samples V p.k g) → Fin (mass G w),
      H = trial G p S g w u ∧ Spans G H (2*G.W) S

def Lost (G : Graph V) (S : Finset V) (p : Size V) (g : ℕ) :=
  ∃ w, Trace G S p g (cap G g) w

theorem outcomes (m : 0 < G.E.card) (pre : Trace G S p g t w) (fuel : ℕ)
    (eq : t+fuel = cap G g) :
    Lost G S p g ∨ ∃ H, Won G S p g H := by
  induction fuel generalizing t w with
  | zero => simp at eq; exact Or.inl ⟨w,eq ▸ pre⟩
  | succ fuel ih =>
    have hm := update_mass (updates_of_trace pre) m
    have ht : t < cap G g := by omega
    have ex : ∃ u : Fin (samples V p.k g) → Fin (mass G w),
        ¬Retry G S p w g (imageOf (pick G w) u) := by
      by_contra! all
      have e := retry_count hm p S g
      rw [filter_true_of_mem (fun i _ => all i),card_univ,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_fin] at e
      have := Nat.pow_pos (n := samples V p.k g) hm
      omega
    obtain ⟨u,nr⟩ := ex
    by_cases ok : Spans G (trial G p S g w u) (2*G.W) S
    · exact Or.inr ⟨_,t,ht,w,pre,u,rfl,ok⟩
    have sub : imageOf (pick G w) u ⊆ G.E :=
      sample_sub (fun i => (ticket G w i).1.property) u
    obtain ⟨D,a,b,miss⟩ := missed_pair (finish_sub sub) ok
    have low : LowCost p w g (imageOf (pick G w) u) D :=
      by_contra fun h => nr ⟨ok,D,a,b,miss,h⟩
    exact ih (.step pre ht u a b miss low) (by omega)

theorem loss_bound (m : 0 < G.E.card) (loss : Lost G S p g) (ok : Spans G K (2*G.W) S) :
    g < K.card := by
  obtain ⟨w,tr⟩ := loss
  exact exhausted (updates_of_trace tr) m ok

def Result (G : Graph V) (p : Size V) (S : Finset V) (H : Edges V) :=
  (active G S = ∅ ∧ H = ∅) ∨
  (active G S ≠ ∅ ∧ ∃ g, 0 < g ∧ (∀ i, 0 < i → i < g → Lost G S p i) ∧ Won G S p g H)

theorem result_exists (G : Graph V) (p : Size V) (S : Finset V) :
    ∃ H, Result G p S H := by
  by_cases a : active G S = ∅
  · exact ⟨∅,Or.inl ⟨a,rfl⟩⟩
  have m := nontrivial_cost a (input_ok G S)
  have tr (i : ℕ) : Lost G S p i ∨ ∃ H, Won G S p i H :=
    outcomes m .start _ (zero_add _)
  have ex : ∃ i, 0 < i ∧ ∃ H, Won G S p i H :=
    ⟨_,m,(tr G.E.card).resolve_left fun l => (loss_bound m l (input_ok G S)).false⟩
  obtain ⟨pos,H,win⟩ := Nat.find_spec ex
  refine ⟨H,Or.inr ⟨a,_,pos,?_,win⟩⟩
  intro i ip less
  exact (tr i).resolve_right fun e => Nat.find_min ex less ⟨ip,e⟩


end
end MLWAS.Continuous.Cube

