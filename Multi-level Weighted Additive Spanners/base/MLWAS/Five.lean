import MLWAS.Patches
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {p : Param V} {draw : Fin N → Sym2 V}

def root (V : Type) [Fintype V] : Param V :=
  ⟨(Fintype.card V).sqrt+1,Nat.succ_pos _,(Nat.lt_succ_sqrt _).le⟩

def overhead (G : Graph V) :=
  levels G * width G * (2*codeBits G + 8*hubBits V)

def trial (G : Graph V) (p : Param V) (S : Finset V) (c : ℕ) (draw : Fin N → Sym2 V)
    (w : Fin (reps G p.B c) → Fin N) :=
  finish G (imageOf draw w) S p

def Plan (G : Graph V) (S : Finset V) (c : ℕ) (draw : Fin N → Sym2 V) :=
  Admissible G S c N draw ∧ ∀ A, Spans G A (2*G.W) S → c ≤ A.card

omit [Fintype V] in
theorem plan_exists (ne : active G S ≠ ∅) : ∃ c N draw, Plan G S c (N := N) draw := by
  have lp : ∀ A, Spans G A (2*G.W) S → ExistsPlan G S A.card := by
    intro A h
    have := active_lower h
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    exact integral h (by omega)
  have h : ∃ k, ExistsPlan G S k :=
    ⟨_,lp G.E ⟨Subset.rfl,fun _ _ _ _ _ w => ⟨_,w,Nat.le_add_right ..⟩⟩⟩
  obtain ⟨N,f,pl⟩ := Nat.find_spec h
  exact ⟨_,N,f,pl,fun A ok => Nat.find_min' h (lp A ok)⟩

theorem sample_size {α β : Type} (f : α → β) (w : Fin k → α) :
    (imageOf f w).card ≤ k := card_image_le.trans (by simp)

theorem sample_sub {α β : Type} {f : α → β} {U : Finset β} (h : ∀ i, f i ∈ U)
    (w : Fin k → α) : imageOf f w ⊆ U := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact h _

theorem trial_success (pl : Admissible G S c N draw)
    (w : Fin (reps G p.B c) → Fin N) (r : Reliable G draw c p.B (imageOf draw w)) :
    Spans G (trial G p S c draw w) (2*G.W) S :=
  ⟨finish_sub (sample_sub pl.2.2.1 w),fun _ hx _ hy => finish_covers pl r hx hy⟩

/-- Exact failure count over all uniform samples. The verifiable acceptance
    condition is just the original distance test. -/
theorem trial_probability (pl : Admissible G S c N draw) (p : Param V) :
    (univ.filter (fun w : Fin (reps G p.B c) → Fin N =>
      ¬ Spans G (trial G p S c draw w) (2*G.W) S)).card * 2 ≤ N^reps G p.B c := by
  obtain ⟨a,b⟩ := reliable_draw pl.2.1 p.pos G draw c
  apply le_trans _ a
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro w hw
  by_contra n
  exact (mem_filter.mp hw).2 (trial_success pl w (b w n))

theorem trial_size (pl : Plan G S c draw) (w : Fin (reps G p.B c) → Fin N)
    (ok : Spans G K (2*G.W) S) :
    (trial G p S c draw w).card ≤ overhead G * p.B * K.card := by
  apply (finish_size ..).trans
  apply le_trans (Nat.add_le_add (sample_size draw w) le_rfl)
  unfold reps overhead
  have s := pl.2 K ok
  have a := active_lower ok
  calc
    _ ≤ 2*(levels G*K.card)*(codeBits G*(p.B*width G)) +
      levels G*(4*p.B*hubBits V*(2*K.card)*width G) := by gcongr
    _ = _ := by ring

def Output (G : Graph V) (p : Param V) (S : Finset V) (H : Edges V) :=
  (active G S = ∅ ∧ H = ∅) ∨
    ∃ c N, ∃ draw : Fin N → Sym2 V, Plan G S c draw ∧
      ∃ w : Fin (reps G p.B c) → Fin N, H = trial G p S c draw w ∧ Spans G H (2*G.W) S

theorem output_exists (G : Graph V) (p : Param V) (S : Finset V) :
    ∃ H, Output G p S H := by
  by_cases e : active G S = ∅
  · exact ⟨∅,Or.inl ⟨e,rfl⟩⟩
  obtain ⟨c,N,draw,pl⟩ := plan_exists e
  obtain ⟨w,r⟩ := reliable_exists pl.1 p.pos
  exact ⟨_,Or.inr ⟨c,N,draw,pl,w,rfl,trial_success pl.1 w r⟩⟩

theorem output_spec (o : Output G p S H) : Spans G H (2*G.W) S ∧
    ∀ K, Spans G K (2*G.W) S → H.card ≤ overhead G * p.B * K.card := by
  rcases o with ⟨e,rfl⟩|⟨c,N,draw,pl,w,rfl,h⟩
  · exact ⟨trivial_level e,by simp⟩
  exact ⟨h,fun _ ok => trial_size pl w ok⟩

variable {T : ℕ → Finset V} {L : ℕ} {R f : ℕ → Edges V}

theorem root_bound (S : Finset V) :
    ((root V).B : ℝ)*Real.sqrt S.card ≤ 2*Fintype.card V := by
  let n := Fintype.card V
  have a : (n.sqrt:ℝ) ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have b := Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_univ S))
  change (↑(n.sqrt + 1):ℝ)*Real.sqrt S.card ≤ 2*n
  rw [Nat.cast_add,Nat.cast_one]
  by_cases z : n = 0
  · have c : S.card = 0 := Nat.eq_zero_of_le_zero ((card_le_univ S).trans z.le)
    simp [c,z]
  have l : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr
    (by exact_mod_cast Nat.pos_of_ne_zero z)
  calc
    _ ≤ (Real.sqrt n + Real.sqrt n)*Real.sqrt n := by gcongr
    _ = _ := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

/-- Theorem 5 with a new single-level subroutine. Holds for every accepted
    choice at each level, against every feasible family, including ties and
    disconnected terminal sets. -/
theorem theorem_five (nested : Antitone T)
    (out : ∀ i < L, Output G (root V) (T i) (f i))
    (ok : Feasible (network G (2*G.W) T nested) L R) :
    Feasible (network G (2*G.W) T nested) L (rounding L f) ∧
    (cost L (rounding L f):ℝ)*Real.sqrt (T 0).card ≤
      8 * overhead G * Fintype.card V * cost L R := by
  obtain ⟨good,bound⟩ := approx_round
    (P := network G (2*G.W) T nested) (L := L) (q := (overhead G:ℝ)*(root V).B) (by positivity)
    (f := f) (fun i hi => (output_spec (out i hi)).1)
    (fun i hi H h => by exact_mod_cast (output_spec (out i hi)).2 H h) ok
  refine ⟨good,(mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)).trans ?_⟩
  convert mul_le_mul_of_nonneg_left (root_bound (T 0))
    (show 0 ≤ 4 * (overhead G:ℝ) * cost L R by positivity) using 1 <;> ring

theorem uniform_five (G : Graph V) (nested : Antitone T) (L : ℕ) :
    ∃ f, (∀ i < L, Output G (root V) (T i) (f i)) ∧
      Feasible (network G (2*G.W) T nested) L (rounding L f) ∧
      ∀ R, Feasible (network G (2*G.W) T nested) L R →
        (cost L (rounding L f):ℝ)*Real.sqrt (T 0).card ≤
          8*overhead G*Fintype.card V*cost L R := by
  let f := fun i => (output_exists G (root V) (T i)).choose
  have out : ∀ i < L, Output G (root V) (T i) (f i) :=
    fun i _ => (output_exists G (root V) (T i)).choose_spec
  exact ⟨f,out,round_valid (fun i hi => (output_spec (out i hi)).1),
    fun _ ok => (theorem_five nested out ok).2⟩

end
end MLWAS.Repair
