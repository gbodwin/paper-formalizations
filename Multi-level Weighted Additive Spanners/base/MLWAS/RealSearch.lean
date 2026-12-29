import MLWAS.RealProgress
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)

variable [Fintype V] {w : Weights V} {g : ℕ} {p : Param V}

theorem low_or_dense (good : Reliable G (pick G w) (4*g) p.B H)
    (m : Miss H D) (high : ¬LowCost w g H D) :
    ∃ j < levels G, p.B * scale j ≤ (region H D (scale j)).card := by
  by_contra! thin
  let c := 4*g
  let N := mass G w
  let draw := pick G w
  let B := p.B
  have dim : 0 < levels G := Nat.succ_pos _
  have small : ∀ j ∈ range (levels G),
      (levels G:ℝ)*c*(∑ i, band H D j (draw i)) < N := by
    intro j hj
    have val := thin j (mem_range.mp hj)
    have size := (label_size H D (scale j)).trans (Nat.mul_le_mul_right (width G) val.le)
    rw [mul_right_comm B] at size
    have h := good j (mem_range.mp hj) _ size (missed m _)
    rw [fee_sum,← mul_div_assoc, div_lt_iff₀ (by unfold scale; positivity)]
    exact_mod_cast h
  have fail := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr dim.ne') small
  rw [← mul_sum,sum_comm,sum_const,card_range,nsmul_eq_mul] at fail
  have ge : (N:ℝ) ≤ c * ∑ i, toll H D (draw i) := le_of_not_gt high
  have bad := mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg (α := ℝ) (levels G))
  rw [← mul_assoc] at bad
  exact fail.not_ge bad

def trial (G : Graph V) (p : Param V) (S : Finset V) (c : ℕ) (draw : Fin N → Sym2 V)
    (w : Fin (reps G p.B c) → Fin N) :=
  finish G (imageOf draw w) S p

def Retry (G : Graph V) (S : Finset V) (p : Param V) (w : Weights V)
    (g : ℕ) (H : Edges V) :=
  ¬Spans G (finish G H S p) (2*G.W) S ∧
    ∃ D : Trip G, D.x ∈ S ∧ D.y ∈ S ∧ Miss (finish G H S p) D ∧ ¬LowCost w g H D

theorem miss_base (h : Miss (finish G H S p) D) : Miss H D := by
  rintro ⟨_,l,q⟩
  exact h ⟨_,l,q.mono subset_union_left⟩

theorem cannot_retry (subH : H ⊆ G.E) (good : Reliable G (pick G w) (4*g) p.B H) :
    ¬ Retry G S p w g H := by
  rintro ⟨_,D,hx,hy,r,high⟩
  let x := D.x
  let y := D.y
  have eq : x ≠ y := by
    intro e
    apply r
    change Within G _ x y _
    rw [e]
    exact ⟨0,by have := nonneg Subset.rfl D.path; have := G.pos; unfold limit; linarith,.nil _⟩
  have a : x ∈ active G S := mem_filter.mpr ⟨hx,y,hy,Ne.symm eq,_,D.path⟩
  have b : y ∈ active G S := mem_filter.mpr ⟨hy,x,hx,eq,_,D.path.rev⟩
  let e : ↥(demandsReach G univ) := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,_,D.path⟩⟩
  have ed : demandTrip G univ e = D := by
    have eq' := le_antisymm ((demandTrip G univ e).shortest _ D.path)
      (D.shortest _ (demandTrip G univ e).path)
    have same : ∀ a b : Trip G, a.x = b.x → a.y = b.y → a.len = b.len → a = b := by
      rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
      simp
      grind
    exact same _ _ rfl rfl eq'
  have h : H ⊆ finish G H S p := subset_union_left
  obtain ⟨j,hj,sz⟩ := low_or_dense good (miss_base r) high
  have mem : region H D (scale j) ∈ tasks G H p.B (scale j) :=
    mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_attach ..,by exact congrArg (fun d => region H d (scale j)) ed⟩,sz⟩
  obtain ⟨z,hz,hc⟩ := (choose_hubs G H p.pos p.sq (scale j)
    (by unfold scale; positivity)).choose_spec.2 _ mem
  obtain ⟨i,live,cheap⟩ := (mem_filter.mp hc).2
  have sub : attachAll G H (active G S) (hubsAt G H p j) (scale j) ⊆ finish G H S p :=
    fun _ he => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hj,he⟩)
  unfold total left right at cheap
  obtain ⟨u,hu,q⟩ := route subH h sub (x := D.x) a hz live.left (by omega)
  obtain ⟨v,hv,w⟩ := route subH h sub (x := D.y) b hz live.right (by omega)
  have := live.time
  exact r ⟨u+v,by linarith,q.append w.rev⟩

theorem retry_count (hm : 0 < mass G w) (p : Param V) (S : Finset V) (g : ℕ) :
    (univ.filter fun u : Fin (reps G p.B (4*g)) → Fin (mass G w) =>
      Retry G S p w g (imageOf (pick G w) u)).card * 2 ≤ (mass G w)^reps G p.B (4*g) := by
  obtain ⟨a,b⟩ := reliable_draw hm p.pos G (pick G w) (4*g)
  apply le_trans _ a
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro u hu
  by_contra n
  exact cannot_retry (sample_sub (fun i => (ticket G w i).1.property) u) (b u n) (mem_filter.mp hu).2

theorem missed_pair (sub : H ⊆ G.E) (fail : ¬Spans G H (2*G.W) S) :
    ∃ D : Trip G, D.x ∈ S ∧ D.y ∈ S ∧ Miss H D := by
  by_contra! covers
  apply fail
  refine ⟨sub,?_⟩
  intro x hx y hy d path
  let e : ↥(demandsReach G univ) := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,_,path⟩⟩
  let D := demandTrip G univ e
  have h : Within G H D.x D.y (limit D) := by_contra fun r => covers D hx hy r
  obtain ⟨_,l,u⟩ := h
  exact ⟨_,u,l.trans (add_le_add (D.shortest d path) le_rfl)⟩

variable {t : ℕ}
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
  ⟨Subset.rfl,fun _ _ _ _ _ w => ⟨_,w,le_add_of_nonneg_right (by have := G.pos; positivity)⟩⟩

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


end
end MLWAS.Continuous

