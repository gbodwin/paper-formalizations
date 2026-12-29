import EpicFail.Metric

noncomputable section
open scoped ENNReal
namespace EpicFail
variable {V : Type*} [DecidableEq V] {E H : Edges V} {w : Weight V}
  {k f t : ℕ} {L : List (Sym2 V)} {e : Sym2 V}

def Valid (E : Edges V) (f : ℕ) (F : Edges V) : Prop := F ⊆ E ∧ F.card ≤ f

/-- True selects section 2.1, false the literal conditional in Algorithm 1. -/
def Need (exclude : Bool) (E : Edges V) (w : Weight V) (f t : ℕ)
    (H : Edges V) (e : Sym2 V) : Prop :=
  ∃ F, Valid E f F ∧ (exclude = true → e ∉ F) ∧
    t * w e < update H (update (E \ F) w) e

abbrev Rule (V : Type*) := Edges V → Sym2 V → Prop

open Classical in
/-- The list is stored latest first. Process its tail before its head. -/
def run (rule : Rule V) : List (Sym2 V) → Edges V
  | [] => ∅
  | a :: l =>
    let h := run rule l
    if rule h a then insert a h else h

def rank : List (Sym2 V) → Sym2 V → ℕ
  | [], _ => 0
  | a :: l, b => if a = b then l.length else rank l b

def prior (H : Edges V) (r : Sym2 V → ℕ) (a : Sym2 V) :=
  H.filter fun b => r b < r a

def Ordered (H : Edges V) (w : Weight V) (r : Sym2 V → ℕ) : Prop :=
  Set.InjOn r (H : Set (Sym2 V)) ∧ ∀ a ∈ H, ∀ b ∈ H, r b < r a → w b ≤ w a

def Sorted (L : List (Sym2 V)) (w : Weight V) :=
  L.Pairwise fun a b => w b ≤ w a

theorem sorted_exists (E : Edges V) (w : Weight V) :
    ∃ L, List.Nodup L ∧ Sorted L w ∧ L.toFinset = E := by
  classical
  let cmp := fun a b => decide (w b ≤ w a)
  have p := List.mergeSort_perm E.toList cmp
  refine ⟨_, p.nodup_iff.mpr E.nodup_toList, ?_, ?_⟩
  · have h := List.pairwise_mergeSort (le := cmp)
      (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ h g => g.trans h)
      (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) E.toList
    simpa [Sorted, cmp] using h
  · ext e
    simp only [List.mem_toFinset, p.mem_iff, Finset.mem_toList]

variable {rule : Rule V} {a b : Sym2 V}

theorem run_step (rule : Rule V) (a : Sym2 V) (L : List (Sym2 V)) :
    run rule L ⊆ run rule (a :: L) := by
  rw [run]; split
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

theorem run_cases (h : b ∈ run rule (a :: L)) :
    b ∈ run rule L ∨ b = a ∧ rule (run rule L) a := by
  rw [run] at h
  split at h
  · rcases Finset.mem_insert.mp h with hh|hh
    · exact .inr ⟨hh,by assumption⟩
    · exact .inl hh
  · exact .inl h

theorem run_sub (rule : Rule V) (L : List (Sym2 V)) : run rule L ⊆ L.toFinset := by
  induction L with
  | nil => simp [run]
  | cons a L ih =>
    intro e he
    rw [List.toFinset_cons, Finset.mem_insert]
    exact (run_cases he).elim (fun h => .inr (ih h)) (fun h => .inl h.1)

theorem rank_lt (h : a ∈ L) : rank L a < L.length := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    rw [rank, List.length_cons]
    split
    · omega
    · exact Nat.lt_succ_of_lt (ih ((List.mem_cons.mp h).resolve_left (Ne.symm ‹b ≠ a›)))

theorem rank_old (ha : a ∉ L) (hb : b ∈ L) : rank (a :: L) b = rank L b := by
  rw [rank, ite_eq_right (show a ≠ b from fun eq => ha (eq.symm ▸ hb))]

theorem ordered_list (hn : L.Nodup) (hs : Sorted L w) : Ordered L.toFinset w (rank L) := by
  induction L with
  | nil => simp [Ordered, Set.InjOn]
  | cons a L ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨hmax,ho⟩ := List.pairwise_cons.mp hs
    obtain ⟨hi,hw⟩ := ih hl ho
    have lt : ∀ b ∈ L, rank (a :: L) b < rank (a :: L) a := by
      intro b hb
      rw [rank_old ha hb, rank, ite_eq_left rfl]
      exact rank_lt hb
    constructor
    · intro b hb c hc eq
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hb hc
      rcases hb with rfl|hb <;> rcases hc with rfl|hc
      · rfl
      · exact ((lt _ hc).ne' eq).elim
      · exact ((lt _ hb).ne eq).elim
      · rw [rank_old ha hb, rank_old ha hc] at eq
        exact hi (List.mem_toFinset.mpr hb) (List.mem_toFinset.mpr hc) eq
    · intro b hb c hc h
      simp only [List.mem_toFinset, List.mem_cons] at hb hc
      rcases hb with rfl|hb <;> rcases hc with rfl|hc
      · exact (lt_irrefl _ h).elim
      · exact hmax _ hc
      · exact (not_lt_of_ge (lt _ hb).le h).elim
      · rw [rank_old ha hb, rank_old ha hc] at h
        exact hw _ (List.mem_toFinset.mpr hb) _ (List.mem_toFinset.mpr hc) h

theorem inserted (hn : L.Nodup) (he : e ∈ run rule L) :
    rule (prior (run rule L) (rank L) e) e := by
  induction L with
  | nil => simp [run] at he
  | cons a L ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    have old : ∀ b ∈ run rule L, b ∈ L :=
      fun _ h => List.mem_toFinset.mp (run_sub rule L h)
    have lt : ∀ b ∈ run rule L, rank (a :: L) b < rank (a :: L) a := by
      intro b hb
      rw [rank_old ha (old b hb), rank, ite_eq_left rfl]
      exact rank_lt (old b hb)
    rcases run_cases he with ho|⟨rfl,ht⟩
    · suffices prior (run rule (a :: L)) (rank (a :: L)) e =
          prior (run rule L) (rank L) e by rw [this]; exact ih hl ho
      ext b
      simp only [prior, Finset.mem_filter]
      constructor
      · rintro ⟨hb,hr⟩
        rcases run_cases hb with h|⟨rfl,_⟩
        · rw [rank_old ha (old b h), rank_old ha (old e ho)] at hr
          exact ⟨h,hr⟩
        · exact (not_lt_of_ge (lt e ho).le hr).elim
      · rintro ⟨hb,hr⟩
        rw [rank_old ha (old b hb), rank_old ha (old e ho)]
        exact ⟨run_step _ _ _ hb,hr⟩
    · suffices prior (run rule (e :: L)) (rank (e :: L)) e = run rule L by rw [this]; exact ht
      ext b
      simp only [prior, Finset.mem_filter]
      exact ⟨fun ⟨hb,hr⟩ => (run_cases hb).resolve_right (fun h => hr.ne (congrArg _ h.1)),
        fun hb => ⟨run_step _ _ _ hb, lt _ hb⟩⟩

theorem skipped (he : e ∈ L) (hn : e ∉ run rule L) :
    ∃ J ⊆ run rule L, ¬ rule J e := by
  induction L with
  | nil => simp at he
  | cons a L ih =>
    rcases List.mem_cons.mp he with rfl|he
    · refine ⟨_,run_step _ _ _,fun h => hn ?_⟩
      rw [run]; split
      · exact Finset.mem_insert_self _ _
      · contradiction
    · obtain ⟨J,hj,hs⟩ := ih he (fun h => hn (run_step _ _ _ h))
      exact ⟨J, hj.trans (run_step _ _ _), hs⟩

theorem correct_of_skip (hL : L.toFinset = E) (ht : 0 < t)
    (hskip : ∀ J : Edges V, ∀ x y, ¬ rule J s(x,y) →
      ∀ F, Valid E f F → s(x,y) ∈ E \ F →
      dist J (update (E \ F) w) x y ≤ t * w s(x,y)) :
    EFT E (run rule L) w f t := by
  intro F hF hf x y
  refine ⟨updated_ge _ _ _ _ _,stretch ht ?_⟩
  intro u v he
  by_cases h : s(u,v) ∈ run rule L
  · rw [updated_eq h]
    exact (direct he).trans (le_mul_of_one_le_left' (Nat.one_le_cast.mpr ht))
  · obtain ⟨J,hj,hno⟩ := skipped
      (List.mem_toFinset.mp (hL.symm ▸ (Finset.mem_sdiff.mp he).1)) h
    exact (more_edges hj).trans (hskip J u v hno F ⟨hF,hf⟩ he)

/-- Theorem 3.1, for either reading of the conditional, in any processing order. -/
theorem algorithm_one_correct (exclude : Bool) (hL : L.toFinset = E) (hk : 0 < k) :
    EFT E (run (Need exclude E w f (2*k-1)) L) w f (2*k-1) := by
  refine correct_of_skip hL (by omega) ?_
  exact fun _ _ _ hn F hF he => le_of_not_gt fun h =>
    hn ⟨F,hF,fun _ => (Finset.mem_sdiff.mp he).2,h⟩

end EpicFail
