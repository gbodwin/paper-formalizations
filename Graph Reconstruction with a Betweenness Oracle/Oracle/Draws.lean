import Oracle.Main

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V I A : Type} {G : SimpleGraph V} {B : Finset V} {k : ℕ}

theorem Program.sumE (t : Program V A k) (s : Finset I) (f : I → A → ℚ) :
    t.E G (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, t.E G (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [sum_insert hi,Program.addE,ih]

def draws (h : B.Nonempty) : ℕ → Program V (Finset V) 0
  | 0 => .ret ∅
  | k+1 => .draw B h fun x => (draws h k).map (insert x)

theorem supported (h : B.Nonempty) (m : ℕ) (f : Finset V → ℚ)
    (p : ∀ Y, Y ⊆ B → Y.card ≤ m → f Y = 0) : (draws h m).E G f = 0 := by
  induction m generalizing f with
  | zero => exact p _ (empty_subset _) le_rfl
  | succ m ih =>
    rw [draws,Program.E,sum_eq_zero,zero_div]
    intro x hx
    rw [Program.mapE]
    exact ih _ fun Y s c => p _ (insert_subset hx s) ((card_insert_le _ _).trans (by omega))

theorem misses (h : B.Nonempty) (m : ℕ) (F : V → Prop) [DecidablePred F] :
    (draws h m).E G (fun Y => bit (∀ y ∈ Y, F y)) =
      (((B.filter F).card:ℚ) / B.card)^m := by
  induction m with
  | zero => simp [draws,Program.E,bit]
  | succ m ih =>
    rw [draws,Program.E]
    have e (x) : ((draws h m).map (insert x)).E G (fun Y => bit (∀ y ∈ Y, F y)) =
        if F x then (((B.filter F).card:ℚ) / B.card)^m else 0 := by
      rw [Program.mapE]
      by_cases a : F x
      · simpa [a] using ih
      · simp [a,bit]
    simp_rw [e]
    rw [← sum_filter,sum_const,nsmul_eq_mul,pow_succ]
    ring

theorem stepPow (n k : ℕ) :
    n^(k+1) + (k+1)*n^k ≤ (n+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.mul_le_mul_right (n+1) ih
    rw [pow_succ _ (k+1),pow_succ _ (k+1)]
    rw [pow_succ n k] at this ⊢
    nlinarith [Nat.zero_le ((k+1)*n^k)]

/-- Count strict record events, including tied distances. -/
theorem records (f : V → ℕ) (k : ℕ) (B : Finset V) :
    (k+1)*(∑ w ∈ B, (B.filter (fun b => f w < f b)).card^k) ≤ B.card^(k+1) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : B.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨a,ha,small⟩ := exists_min_image B f h
    let Y := B.erase a
    have eq : B = insert a Y := (insert_erase ha).symm
    have sz : B.card = Y.card+1 := (card_erase_add_one ha).symm
    have old (w) (hw : w ∈ Y) : B.filter (fun b => f w < f b) = Y.filter (fun b => f w < f b) := by
      rw [eq,filter_insert,ite_eq_right (not_lt.mpr (small w (mem_erase.mp hw).2))]
    have one : B.filter (fun b => f a < f b) ⊆ Y := by
      intro x hx
      obtain ⟨h,l⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨fun e => by simp [e] at l,h⟩
    rw [← add_sum_erase _ _ ha,sz,Nat.mul_add]
    have e : (∑ w ∈ Y, (B.filter (fun b => f w < f b)).card^k) =
        ∑ w ∈ Y, (Y.filter (fun b => f w < f b)).card^k :=
      sum_congr rfl fun w hw => by rw [old w hw]
    rw [show B.erase a = Y from rfl,e,Nat.add_comm]
    exact (Nat.add_le_add (ih Y (erase_ssubset ha)) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (card_le_card one) k))).trans (stepPow _ _)

def better (B A : Finset V) (G : SimpleGraph V) (z : V) := B.filter fun w => Closer G A w z

theorem fewer (h : B.Nonempty) (k : ℕ) (G : SimpleGraph V) (z : V) :
    (draws h k).E G (fun A => ((better B A G z).card:ℚ)) ≤ (B.card:ℚ)/(k+1) := by
  let f (w : V) := G.dist w z
  have b : (0:ℚ) < B.card := by exact_mod_cast card_pos.mpr h
  have e (A : Finset V) : ((better B A G z).card:ℚ) = ∑ w ∈ B, bit (∀ y ∈ A, f w < f y) := by
    unfold better bit Closer f
    let P := fun w => ∀ y ∈ A, G.dist w z < G.dist y z
    let _ : DecidablePred P := fun _ => Classical.propDecidable _
    exact (sum_boole (R := ℚ) P B).symm
  simp_rw [e]
  rw [Program.sumE _ B (fun w A => bit (∀ y ∈ A, f w < f y))]
  simp_rw [misses,div_pow]
  rw [← sum_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm, mul_comm (B.card : ℚ),← pow_succ]
  exact_mod_cast records f k B

end
end Oracle
