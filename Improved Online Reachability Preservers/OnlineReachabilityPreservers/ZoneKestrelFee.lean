import OnlineReachabilityPreservers.ZoneKestrelLedger

/-! Sum the cost of peeling over all pairs of colors. A path is charged
once per vertex color and a vertex once per path color. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Kestrel
open Finset SharedBins
variable {n p M k r q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

def Clean (half : Bool) (n p k M : ℕ) : Prop :=
  ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
    (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
    M ≤ 8*mass out ∧ mass out ≤ M ∧ frozenListCaps n p M out

structure Failure (half : Bool) (n p k M : ℕ) (rows : Fin p → List (Fin n)) : Prop where
  ss : ∀ i, (rows i).Nodup
  legal : localOrderAdmissible half k rows
  upper : mass rows ≤ M
  hn : 0 < n
  hp : 0 < p
  dense : 8*n ≤ M
  long : 8*p ≤ M
  fail : ¬Clean half n p k M

theorem Failure.sub (h : Failure half n p k M rows)
    {cut : Fin p → List (Fin n)} (part : ∀ i, (cut i).Sublist (rows i)) :
    Failure half n p k M cut :=
  ⟨fun i => (part i).nodup (h.ss i),localOrderAdmissible_of_sublist h.ss part h.legal,
    (sum_le_sum fun i _ => (part i).length_le).trans h.upper,h.hn,h.hp,h.dense,h.long,h.fail⟩

theorem Failure.cell (h : Failure half n p k M rows)
    (D : Finset (Fin n)) (I : Finset (Fin p))
    (deg : ∀ v ∈ D, (hits rows v ∩ I).card ≤ 4*M/n)
    (len : ∀ i ∈ I, (SharedBins.marks rows i ∩ D).card ≤ 4*M/p) :
    4*n*p*(∑ i ∈ I, (SharedBins.marks rows i ∩ D).card) ≤ p*M*D.card + n*M*I.card := by
  let cut (i) := (rows i).filter fun v => decide (i ∈ I ∧ v ∈ D)
  have c := h.sub (cut:=cut) (fun i => List.filter_sublist)
  have eq (i) : SharedBins.marks cut i = if i ∈ I then SharedBins.marks rows i ∩ D else ∅ := by
    ext v
    by_cases m : i ∈ I <;> simp [SharedBins.marks,cut,m]
  have dd (v) : (hits cut v).card ≤ 4*M/n := by
    by_cases m : v ∈ D
    · refine (card_le_card ?_).trans (deg v m)
      intro i hi
      have a := mem_occurrences.mp hi
      rw [eq] at a
      split at a
      · exact mem_inter.mpr ⟨mem_occurrences.mpr (mem_inter.mp a).1,by assumption⟩
      simp at a
    have empty : hits cut v = ∅ := by
      ext i
      simp only [hits,mem_occurrences,eq]
      split <;> simp [m]
    simp [empty]
  by_contra! big
  apply h.fail
  refine regularization_list_frozen_of_positive_capped_rectangle cut c.ss c.legal h.hn h.hp
    (by have := h.dense; omega) (by have := h.long; omega) ?_ dd c.upper D I
    ((card_le_univ D).trans_eq (Fintype.card_fin n))
    ((card_le_univ I).trans_eq (Fintype.card_fin p)) ?_
  · intro i
    rw [← List.toFinset_card_of_nodup (c.ss i)]
    change (SharedBins.marks cut i).card ≤ _
    rw [eq]
    split
    · exact len _ (by assumption)
    simp
  have same : (∑ i ∈ I, (SharedBins.marks cut i ∩ D).card) = ∑ i ∈ I, (SharedBins.marks rows i ∩ D).card := by
    apply sum_congr rfl
    intro i mi
    rw [eq,ite_eq_left mi,inter_eq_left.mpr inter_subset_right]
  change _ < ((∑ i ∈ I, (SharedBins.marks cut i ∩ D).card : ℕ) : ℝ)
  rw [same]
  have real : (p:ℝ)*M*D.card + (n:ℝ)*M*I.card <
      4*(n:ℝ)*p*(↑(∑ i ∈ I, (SharedBins.marks rows i ∩ D).card : ℕ):ℝ) := by exact_mod_cast big
  have hn := h.hn
  have hp := h.hp
  field_simp
  linarith

theorem Failure.grid (h : Failure half n p k M rows)
    (f : Fin p → Fin r) (g : Fin n → Fin q)
    (off : ∀ v, v ∉ C → hits rows v = ∅) (none : ∀ i, i ∉ B → SharedBins.marks rows i = ∅)
    (deg : ∀ v a, load (hits rows v) f a ≤ 4*M/n)
    (len : ∀ i b, load (SharedBins.marks rows i) g b ≤ 4*M/p) :
    4*n*p*mass rows ≤ r*(p*M*C.card) + q*(n*M*B.card) := by
  let D (b) := C.filter fun v => g v = b
  let I (a) := B.filter fun i => f i = a
  have pay := sum_le_sum (s:=univ) fun a => fun _ =>
    sum_le_sum (s:=univ) fun b => fun _ => h.cell (D b) (I a)
      (fun v _ => (card_le_card (fun i m => mem_filter.mpr
        ⟨(mem_inter.mp m).1,(mem_filter.mp (mem_inter.mp m).2).2⟩)).trans (deg v a))
      (fun i _ => (card_le_card (fun v m => mem_filter.mpr
        ⟨(mem_inter.mp m).1,(mem_filter.mp (mem_inter.mp m).2).2⟩)).trans (len i b))
  have cntD : (∑ b, (D b).card) = C.card := total C g
  have cntI : (∑ a, (I a).card) = B.card := total B f
  have column (i) (b) : SharedBins.marks rows i ∩ D b =
      (SharedBins.marks rows i).filter fun v => g v = b := by
    ext v
    simp only [mem_inter,D,mem_filter]
    refine ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,?_,e.2⟩⟩
    by_contra miss
    have m := mem_occurrences.mpr e.1
    exact notMem_empty _ (show i ∈ (∅ : Finset (Fin p)) from (off v miss) ▸ (show i ∈ hits rows v from m))
  have count (a) : (∑ b, ∑ i ∈ I a, (SharedBins.marks rows i ∩ D b).card) =
      ∑ i ∈ I a, (rows i).length := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp_rw [column]
    exact (total (SharedBins.marks rows i) g).trans (List.toFinset_card_of_nodup (h.ss i))
  have whole : (∑ a, ∑ i ∈ I a, (rows i).length) = mass rows := by
    unfold I
    rw [sum_fiberwise]
    refine sum_subset (subset_univ _) ?_
    intro i _ away
    rw [← List.toFinset_card_of_nodup (h.ss i)]
    change (SharedBins.marks rows i).card = 0
    rw [none _ away,card_empty]
  simp only [sum_add_distrib,← mul_sum,count,whole,cntD,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,cntI] at pay
  simpa only [mul_left_comm (p*M) r,mul_left_comm (n*M) q] using pay

end OnlineReachabilityPreservers.Kestrel
