import CandidateFamily

/-! Exact edge count and simultaneous ε-stretch for both constructions. -/
namespace PathDiscrepancy.Ladder.Candidate
open Finset
variable {n k : ℕ} {F : Finset (Finset ℕ)} {d : ℤ}

def positions (n k : ℕ) : Finset Slot :=
  (scatter k (range (n+1)) ×ˢ {none}) ∪ (range (n*k) ×ˢ {some false,some true})

theorem positions_eq (hk : 0 < k) : thinKeys n k = (positions n k).image keyAt := by
  ext e
  constructor
  · intro h
    obtain ⟨u,w⟩ := key_iff.mp h
    obtain ⟨⟨j,_|b⟩,m,rfl⟩ := mem_image.mp u
    · have dv : k ∣ j := by simpa [keep,keyAt] using w
      obtain ⟨i,rfl⟩ := dv
      have a : k*i ≤ n*k := by simp [slots] at m; omega
      rw [Nat.mul_comm k i] at a
      have t := Nat.le_of_mul_le_mul_right a hk
      exact mem_image.mpr ⟨(k*i,none),mem_union.mpr (.inl (mem_product.mpr
        ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),Nat.mul_comm _ _⟩,mem_singleton_self _⟩)),rfl⟩
    have a : j < n*k ∧ some b ∈ ({some false,some true} : Finset (Option Bool)) := by
      simpa [slots] using m
    exact mem_image.mpr ⟨(j,some b),mem_union.mpr (.inr (mem_product.mpr
      ⟨mem_range.mpr a.1,a.2⟩)),rfl⟩
  intro h
  obtain ⟨⟨j,_|b⟩,m,rfl⟩ := mem_image.mp h
  · have g : j ∈ scatter k (range (n+1)) := by simpa [positions] using m
    obtain ⟨i,t,rfl⟩ := mem_image.mp g
    have a : i*k < n*k+1 := Nat.lt_succ_of_le
      (Nat.mul_le_mul_right k (Nat.le_of_lt_succ (mem_range.mp t)))
    exact key_iff.mpr ⟨mem_image_of_mem _ (rung_slot _ a),by simp [keep,keyAt]⟩
  have a : j < n*k := by
    simp [positions] at m
    exact m
  exact key_iff.mpr ⟨mem_image_of_mem _ (side_slot j (Nat.succ_lt_succ a) b),
    by simp [keep,keyAt]⟩

theorem key_count (n : ℕ) (hk : 0 < k) : (thinKeys n k).card = n+1+2*(n*k) := by
  have sep : Disjoint (scatter k (range (n+1)) ×ˢ ({none} : Finset (Option Bool)))
      (range (n*k) ×ˢ {some false,some true}) := by
    rw [disjoint_left]
    rintro ⟨i,b⟩ h m
    simp at h m
    grind
  have eq : (scatter k (range (n+1))).card = n+1 := by
    rw [scatter,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hk h),card_range]
  rw [positions_eq hk,card_image_of_injective _ (show Function.Injective keyAt from fun u v => slot_inj u v),
    positions,card_union_of_disjoint sep]
  simp [eq,Nat.mul_comm]

def relative {α : Type*} [DecidableEq α] (U : Finset α) (R : α → α → Prop)
    (ε : ℝ) (p : List α) : Prop :=
  ∀ q : List α, q.toFinset ⊆ U → q.IsChain R → q.head? = p.head? →
    q.getLast? = p.getLast? → (hops p : ℝ) ≤ (1+ε) * hops q

def Result (n k : ℕ) (F : Finset (Finset ℕ)) (d : ℤ) (ε : ℝ) : Prop :=
  Certificate n k F d ∧
  ∀ p ∈ family (n*k+1) (rows k F),
    relative (verts (n*k+1)) (thin k) ε p ∧
    relative (thinKeys n k) line ε (Edges.edges p)

theorem realize {ε : ℝ} (pos : 0 < ε) (h : Certificate n (count ε) F d) :
    Result n (count ε) F d ε := by
  refine ⟨h,?_⟩
  intro p hp
  obtain ⟨_,_,_,a,_,_,_,b⟩ := h.paths _ hp
  exact ⟨fun q m g x y => real_stretch pos (a q m g x y),
    fun q m g x y => real_stretch pos (b q m g x y)⟩

theorem candidate {ε : ℝ} (pos : 0 < ε) (r : ℕ) :
    let N := 2^(2*r+6)
    let K := count ε
    0 < K ∧ (thinKeys N K).card = N+1+2*(N*K) ∧
    Result N K (range N).powerset ((N:ℤ)/2) ε ∧
    ∃ A : Finset (Finset ℕ), A.card ≤ N ∧ Result N K A (2*(2:ℤ)^r) ε := by
  have hk := (count_bounds pos).1
  obtain ⟨A,b,h⟩ := small_family r hk
  exact ⟨hk,key_count _ hk,realize pos (all_subsets (Nat.two_pow_pos _) hk),
    A,b,realize pos h⟩

theorem one_column (r : ℕ) :
    let N := 2^(2*r+6)
    (thinKeys N 1).card = N+1+2*N ∧
    Result N 1 (range N).powerset ((N:ℤ)/2) 1 ∧
    ∃ A : Finset (Finset ℕ), A.card ≤ N ∧ Result N 1 A (2*(2:ℤ)^r) 1 := by
  have t := (candidate (ε := 1) (by norm_num) r).2
  simpa only [count,div_one,Nat.ceil_one,Nat.mul_one] using t

end PathDiscrepancy.Ladder.Candidate
