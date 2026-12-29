import VFTEmulators.QuotaPrune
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
def enough (τ d : ℕ) :=
    ∃ T : Finset (Word B), N*d^k ≤ T.card ∧
      ∀ p ∈ T, SALA D.G D.π D.rank D.F k p ∧
        ∃ uv, endsAt D.G D.π p uv ∧ p ∈ chosen D τ k uv
def half (P : Sym2 B → Fin k → Finset (Finset V)) (d : ℕ) :=
  ∀ i, 32*k^2*(∑ e ∈ D.G, (P e i).card) ≤ D.G.card*d^i.val

omit [Fintype V] [Fintype B] [DecidableEq B] in
theorem addBudgets {A C : Sym2 B → Fin k → Finset (Finset V)}
    (ha : half D A d) (hc : half D C d) (i : Fin k) :
    16*k^2*(∑ e ∈ D.G, (A e i ∪ C e i).card) ≤ D.G.card*d^i.val := by
  apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum (fun e _ => card_union_le (A e i) (C e i))))
  rw [sum_add_distrib]
  nlinarith only [ha i,hc i]

theorem countWith (record : GreedyRecord D.G D.π D.rank D.F f k G W H)
    (pk : 0 < k) (hd : 0 < d) (df : 4*f ≤ d)
    (width : 32*k*d*Fintype.card B ≤ 2*D.G.card+32*k*d*N)
    (dense : 16*k*d*N ≤ D.G.card)
    (nodes : ∀ e ∈ D.G, ∀ i, ∀ U ∈ P e i, U.card = 2+i.val)
    (first : half D P d) (second : half D (extras D P τ) d) : enough D τ d := by
  have two (e) (h : e ∈ D.G) : (parents D.π e).card = 2 := by
    change ({leftEnd D.π e,rightEnd D.π e} : Finset V).card = 2
    simp [(record.input_edge e h).1]
  obtain ⟨T,lo,all⟩ := obtainMany ⟨0,hd⟩ pk df (record_loopfree record)
    D.inj width record two (sizes D τ nodes) (addBudgets D first second) dense
  exact ⟨T,lo,fun p h => ⟨(all p h).1,root D record (all p h).1 (all p h).2⟩⟩

theorem rescue {g : List (Sym2 V)} (pk : 0 < k) (pl : 0 < L)
    (hf : 0 < f) (hd : 0 < d) (bound : quotaBase k L f ≤ τ)
    (loc : Local D (32*k*d) g) (eq : g.toFinset = S)
    (simple : ∀ x, s(x,x) ∉ S) (size : D.G.card = S.card)
    (block : Barrier D (Record.clearOf D.π P) f (8*L) L) :
    half D (extras D P τ) d := by
  have price1 : price k (Inter.scale k (8*L) L)*f ≤ τ :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans bound
  have pos : 0 < Inter.scale k (8*L) L := by unfold Inter.scale Record.rate; positivity
  intro i
  by_cases z : i.val = 0
  · simp [extras,z]
  apply le_trans (Nat.mul_le_mul_left _ (bill D i))
  rw [size]
  exact amortize pk pos (Nat.pos_of_ne_zero z) price1
    (saturations D τ (by positivity) loc eq simple i.val)
    (sparsePieces D pk (by positivity) pl hf block τ i.val)

end
end VFTEmulators.Aggregate
