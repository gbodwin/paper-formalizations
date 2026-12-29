import ReachabilityPreservers.Deletion
namespace ReachabilityPreservers
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V]

def samples (k : ℕ) (G : Graph V) := Fintype.piFinset (fun _ : Fin k => G)

omit [DecidableEq V] in
theorem samples_card (k : ℕ) (G : Graph V) : (samples k G).card = G.card ^ k :=
  Fintype.card_piFinset_const G k

def failed (G P : Graph V) {k : ℕ} (x : Fin k → V × V) :=
  ∀ i, x i ∈ blocked G P

theorem failed_count (G P : Graph V) (k : ℕ) :
    ((samples k G).filter (failed G P)).card = (blocked G P).card ^ k := by
  rw [← samples_card]
  congr 1
  ext x
  simp only [samples,mem_filter,Fintype.mem_piFinset,failed]
  exact ⟨And.right,fun h => ⟨fun i => (mem_blocked.mp (h i)).1,h⟩⟩

abbrev Cost (V : Type*) := List (V × V) → Graph V → V × V → ℕ

def advance (t : Cost V) (e : V × V) : Cost V :=
  fun es => t (e :: es)

theorem winner_exists (G P : Graph V) (t : Cost V) {k : ℕ} (x : Fin k → V × V)
    (h : ¬failed G P x) :
    ∃ i, x i ∉ blocked G P ∧ ∀ j, x j ∉ blocked G P →
      t [] G (x i) ≤ t [] G (x j) ∧ (t [] G (x i) = t [] G (x j) → i ≤ j) := by
  let I := univ.filter (fun i => x i ∉ blocked G P)
  have ne : I.Nonempty := by
    unfold failed at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,b⟩ := exists_min_image I (fun i => t [] G (x i)*k+i.val) ne
  refine ⟨i,(mem_filter.mp hi).2,fun j hj => ?_⟩
  have w := b j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  change t [] G (x i)*k+i.val ≤ t [] G (x j)*k+j.val at w
  constructor
  · by_contra! lt
    have z := Nat.mul_le_mul_right k lt
    rw [Nat.succ_mul] at z
    omega
  · intro eq
    rw [eq] at w
    exact Nat.le_of_add_le_add_left w

noncomputable def winner (G P : Graph V) (t : Cost V) {k : ℕ} (x : Fin k → V × V)
    (h : ¬failed G P x) := x (winner_exists G P t x h).choose

theorem winner_spec (G P : Graph V) (t : Cost V) {k : ℕ} {x : Fin k → V × V}
    (hx : x ∈ samples k G) (h : ¬failed G P x) :
    winner G P t x h ∈ G ∧ Preserves G (G.erase (winner G P t x h)) P ∧
      ∀ j, x j ∉ blocked G P → t [] G (winner G P t x h) ≤ t [] G (x j) := by
  have e : winner G P t x h ∈ G := Fintype.mem_piFinset.mp hx _
  obtain ⟨a,b⟩ := (winner_exists G P t x h).choose_spec
  exact ⟨e,Classical.byContradiction (fun u => a (mem_blocked.mpr ⟨e,u⟩)),fun j hj => (b j hj).1⟩

/-- Number of equally likely continuations, padding stopped runs by unused draws. -/
def mass (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)^k * mass k n

theorem mass_pos (k m : ℕ) : 0 < mass k m := by
  induction m with
  | zero => simp [mass]
  | succ n ih => rw [mass]; positivity

/-- Count tapes triggering a full deterministic fallback. A row samples with replacement. -/
noncomputable def failures (P : Graph V) (R k : ℕ) : ℕ → Cost V → Graph V → ℕ
  | 0, _, _ => 0
  | m+1, t, G =>
    if G.card ≤ 2*R then 0 else
    ∑ x ∈ samples k G, if h : failed G P x then mass k m
      else failures P R k m (advance t (winner G P t x h)) (G.erase (winner G P t x h))

variable [Fintype V]

theorem half (G P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    {R : ℕ} (upper : RP V P.card S.card ≤ R) (k : ℕ) (big : 2 * R < G.card) :
    2^k * ((samples k G).filter (failed G P)).card ≤ (samples k G).card := by
  rw [failed_count,samples_card,← mul_pow]
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ ((blocked_le G P S src).trans upper)).trans big.le) _

theorem claim_two (P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    {R : ℕ} (upper : RP V P.card S.card ≤ R) (t : Cost V) (k m : ℕ) (G : Graph V) (size : G.card = m) :
    2^k * failures P R k m t G ≤ m * mass k m := by
  induction m generalizing G t with
  | zero => simp [failures]
  | succ m ih =>
    rw [failures]
    split
    · simp
    next big =>
      have u := half G P S src upper k (lt_of_not_ge big)
      rw [mul_sum]
      calc
        _ ≤ ∑ x ∈ samples k G, ((if failed G P x then 2^k * mass k m else 0) + m * mass k m) := by
          refine sum_le_sum fun x hx => ?_
          by_cases h : failed G P x
          · simp [h]
          simp only [h,↓reduceDIte,↓reduceIte,zero_add]
          apply ih
          rw [card_erase_of_mem (winner_spec G P t hx h).1, size]
          rfl
        _ = (2^k * ((samples k G).filter (failed G P)).card) * mass k m +
            (samples k G).card * (m * mass k m) := by
          rw [sum_add_distrib,← sum_filter,sum_const,sum_const]
          simp only [Nat.nsmul_eq_mul]
          ring
        _ ≤ (samples k G).card * mass k m + (samples k G).card * (m * mass k m) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ u) _
        _ = _ := by rw [samples_card,size,mass]; ring

/-- Outcomes and charged parallel update steps. A true flag means fallback. -/
inductive Run (P : Graph V) (R k : ℕ) : Cost V →
    Graph V → Graph V → Bool → ℕ → Prop
  | stop {t G} (small : G.card ≤ 2*R) : Run P R k t G G false 0
  | fallback {t G} (big : 2*R < G.card) {x : Fin k → V × V}
      (hx : x ∈ samples k G) (bad : failed G P x) :
      Run P R k t G (prune P G.toList G) true 0
  | step {t G H b n} (big : 2*R < G.card) {x : Fin k → V × V}
      (hx : x ∈ samples k G) (ok : ¬failed G P x)
      (tail : Run P R k (advance t (winner G P t x ok)) (G.erase (winner G P t x ok)) H b n) :
      Run P R k t G H b (3*k*t [] G (winner G P t x ok) + n)

theorem run_spec (P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    {R : ℕ} (upper : RP V P.card S.card ≤ R) (t : Cost V) {k n : ℕ} {G H : Graph V} {b : Bool}
    (run : Run P R k t G H b n) :
    Preserves G H P ∧ H.card ≤ 2 * R := by
  induction run with
  | stop h => exact ⟨⟨by rfl,fun _ _ => id⟩,h⟩
  | @fallback _ G _ _ _ _ =>
    obtain ⟨p,m⟩ := decremental G P
    exact ⟨p,(minimal_rp m S src).trans (by omega)⟩
  | @step t _ _ _ _ _ _ hx ok _ ih => exact ⟨(winner_spec _ _ t hx ok).2.1.trans ih.1,ih.2⟩


/-- Work of the deterministic service along the committed deletion sequence. -/
inductive Updates : Cost V → Graph V → ℕ → Prop
  | nil {t G} : Updates t G 0
  | cons {t G e n} (he : e ∈ G) (tail : Updates (advance t e) (G.erase e) n) :
      Updates t G (t [] G e + n)

omit [Fintype V] in
theorem charged {P : Graph V} {R k n : ℕ} {G H : Graph V} {b : Bool} {t : Cost V}
    (run : Run P R k t G H b n) :
    ∃ j, Updates t G j ∧ n = 3*k*j := by
  induction run with
  | stop _ | fallback _ _ _ => exact ⟨0,.nil,by simp⟩
  | @step t G H b n _ x hx ok _ ih =>
    obtain ⟨j,u,hj⟩ := ih
    exact ⟨_,.cons (winner_spec G P t hx ok).1 u,by rw [hj,mul_add]⟩

omit [Fintype V] in
theorem run_exists (P : Graph V) (R k : ℕ) (t : Cost V) (G : Graph V) :
    ∃ H b n, Run P R k t G H b n := by
  by_cases small : G.card ≤ 2*R
  · exact ⟨_,_,_,.stop small⟩
  have big := lt_of_not_ge small
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < G.card by omega)
  let x : Fin k → V × V := fun _ => e
  have hx : x ∈ samples k G := Fintype.mem_piFinset.mpr (fun _ => he)
  by_cases h : failed G P x
  · exact ⟨_,_,_,.fallback big hx h⟩
  obtain ⟨H,b,n,r⟩ := run_exists P R k (advance t (winner G P t x h)) (G.erase (winner G P t x h))
  exact ⟨_,_,_,.step big hx h r⟩
termination_by G.card
decreasing_by exact card_erase_lt_of_mem (winner_spec G P t hx h).1

theorem theorem_nine_model (G P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    (t : Cost V) (k C : ℕ) (amortized : ∀ j, Updates t G j → j ≤ C * G.card * S.card) :
    let R := RP V P.card S.card
    (∃ H b n, Run P R k t G H b n) ∧
    (∀ H b n, Run P R k t G H b n → Preserves G H P ∧ H.card ≤ 2*R ∧
      (b = false → n ≤ 3*k*(C*G.card*S.card))) ∧
    0 < mass k G.card ∧
    2^k * failures P R k G.card t G ≤ Fintype.card V ^ 2 * mass k G.card := by
  refine ⟨run_exists _ _ _ _ _,fun H b n r => ?_,mass_pos _ _,?_⟩
  · obtain ⟨p,u⟩ := run_spec P S src le_rfl t r
    obtain ⟨j,w,eq⟩ := charged r
    exact ⟨p,u,fun _ => eq ▸ Nat.mul_le_mul_left _ (amortized j w)⟩
  · apply (claim_two P S src le_rfl t k _ G rfl).trans
    apply Nat.mul_le_mul_right
    simpa only [Fintype.card_prod,sq] using card_le_univ G

end ReachabilityPreservers
