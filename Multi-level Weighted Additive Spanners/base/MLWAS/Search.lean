import MLWAS.Retry
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {w : Weights V} {g : ℕ} {p : Param V}

/-- Retries leave the state unchanged and are omitted from the transcript. -/
inductive Trace (G : Graph V) (S : Finset V) (p : Param V) (g : ℕ) : ℕ → Weights V → Prop
  | start : Trace G S p g 0 (fun _ => 1)
  | step {w : Weights V} {t : ℕ} {D : Trip G}
    (prev : Trace G S p g t w) (lt : t < cap G g)
    (u : Fin (reps G p.B (4*g)) → Fin (mass G w)) :
    D.x ∈ S → D.y ∈ S → Miss (trial G p S (4*g) (pick G w) u) D →
    LowCost w g (imageOf (pick G w) u) D →
    Trace G S p g (t+1) (boost w (imageOf (pick G w) u) D)

theorem updates_of_trace (h : Trace G S p g t w) : Updates G S g t w := by
  induction h with
  | start => exact .start
  | step _ _ _ a b m low ih => exact .step ih a b (miss_base m) low

def Won (G : Graph V) (S : Finset V) (p : Param V) (g : ℕ) (H : Edges V) :=
  ∃ t < cap G g, ∃ w, Trace G S p g t w ∧
    ∃ u : Fin (reps G p.B (4*g)) → Fin (mass G w),
      H = trial G p S (4*g) (pick G w) u ∧ Spans G H (2*G.W) S

def Lost (G : Graph V) (S : Finset V) (p : Param V) (g : ℕ) :=
  ∃ w, Trace G S p g (cap G g) w

theorem outcomes (m : 0 < G.E.card) (pre : Trace G S p g t w) (fuel : ℕ)
    (eq : t+fuel = cap G g) :
    Lost G S p g ∨ ∃ H, Won G S p g H := by
  induction fuel generalizing t w with
  | zero => simp at eq; exact Or.inl ⟨w,eq ▸ pre⟩
  | succ fuel ih =>
    have hm := update_mass (updates_of_trace pre) m
    have ht : t < cap G g := by omega
    have ex : ∃ u : Fin (reps G p.B (4*g)) → Fin (mass G w),
        ¬Retry G S p w g (imageOf (pick G w) u) := by
      by_contra! all
      have e := retry_count hm p S g
      rw [filter_true_of_mem (fun i _ => all i),card_univ,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_fin] at e
      have := Nat.pow_pos (n := reps G p.B (4*g)) hm
      omega
    obtain ⟨u,nr⟩ := ex
    by_cases ok : Spans G (trial G p S (4*g) (pick G w) u) (2*G.W) S
    · exact Or.inr ⟨_,t,ht,w,pre,u,rfl,ok⟩
    have sub : imageOf (pick G w) u ⊆ G.E :=
      sample_sub (fun i => (ticket G w i).1.property) u
    obtain ⟨D,a,b,miss⟩ := missed_pair (finish_sub sub) ok
    have low : LowCost w g (imageOf (pick G w) u) D :=
      by_contra fun h => nr ⟨ok,D,a,b,miss,h⟩
    exact ih (.step pre ht u a b miss low) (by omega)

theorem loss_bound (m : 0 < G.E.card) (loss : Lost G S p g) (ok : Spans G K (2*G.W) S) :
    g < K.card := by
  obtain ⟨w,tr⟩ := loss
  exact exhausted (updates_of_trace tr) m ok

def Result (G : Graph V) (p : Param V) (S : Finset V) (H : Edges V) :=
  (active G S = ∅ ∧ H = ∅) ∨
  (active G S ≠ ∅ ∧ ∃ g, 0 < g ∧ (∀ i, 0 < i → i < g → Lost G S p i) ∧ Won G S p g H)

omit [Fintype V] in
theorem input_ok (G : Graph V) (S : Finset V) : Spans G G.E (2*G.W) S :=
  ⟨Subset.rfl,fun _ _ _ _ _ w => ⟨_,w,Nat.le_add_right ..⟩⟩

omit [Fintype V] in
theorem nontrivial_cost (h : active G S ≠ ∅) (ok : Spans G K (2*G.W) S) :
    0 < K.card := by
  have := active_lower ok
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  omega

theorem result_exists (G : Graph V) (p : Param V) (S : Finset V) :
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

theorem result_spec (r : Result G p S H) :
    Spans G H (2*G.W) S ∧ ∀ K, Spans G K (2*G.W) S →
      H.card ≤ 4*overhead G * p.B * K.card := by
  rcases r with ⟨a,rfl⟩|⟨a,g,_,loss,t,_,w,_,u,rfl,valid⟩
  · exact ⟨trivial_level a,by simp⟩
  refine ⟨valid,?_⟩
  intro K ok
  have gc : g ≤ K.card := by
    by_contra! h
    have l := loss K.card (nontrivial_cost a ok) h
    exact (loss_bound (nontrivial_cost a (input_ok G S)) l ok).false
  apply (finish_size ..).trans
  apply le_trans (Nat.add_le_add (sample_size (pick G w) u) le_rfl)
  unfold reps overhead
  have act := active_lower ok
  have hh : (active G S).card ≤ 2*(4*K.card) := by omega
  calc
    _ ≤ 2*(levels G*(4*K.card))*(codeBits G*(p.B*width G)) +
      levels G*(4*p.B*hubBits V*(2*(4*K.card))*width G) := by gcongr
    _ = _ := by ring

end
end MLWAS.Repair
