import MLWAS.GroupRun
namespace MLWAS.Continuous.Cut
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S Z : Finset V} {D : Trip G} {T : Finset (Trip G)}
variable {p : Move V}

def compute (G : Graph V) (S : Finset V) :=
  (exists_run (Subset.rfl (s:=demand G S))).choose

theorem spec (G : Graph V) (S : Finset V) :
    Spans G (compute G S) (2*G.W) S ∧ ∀ K, Spans G K (2*G.W) S → ∀ Z,
      (compute G S).card ≤ (hubBits V+1)*charge G S K Z := by
  have h : Run G (demand G S) (compute G S) := (exists_run (Subset.rfl (s:=demand G S))).choose_spec
  obtain ⟨sub,cover⟩ := achieved h
  refine ⟨⟨sub,?_⟩,?_⟩
  · intro x hx y hy t p
    by_cases eq : x = y
    · subst y; exact ⟨_,.nil _,by linarith [nonneg Subset.rfl p,G.pos]⟩
    obtain ⟨d,r,l⟩ := shortest Subset.rfl (show ∃ t, Walk G G.E x y t from ⟨_,p⟩)
    let D : Trip G := ⟨x,y,d,r,l⟩
    obtain ⟨_,a,w⟩ := cover D (mem_filter.mpr ⟨Cube.trip_mem _,hx,hy,eq⟩)
    exact ⟨_,w,a.trans (add_le_add (l _ p) le_rfl)⟩
  intro K ok Z
  have sz : (demand G S).card ≤ 2^hubBits V :=
    (card_filter_le ..).trans ((Cube.trip_count G).trans (Repair.pow_bits _).le)
  rw [mul_comm]
  exact_mod_cast (total_cost ok Subset.rfl h Z).trans
    (mul_le_mul_of_nonneg_left ((harm_mono sz).trans (harm_pow _)) (by positivity))

theorem least (G : Graph V) (S : Finset V) (K : Edges V) :
    ∃ Z, ∀ Y, charge G S K Z ≤ charge G S K Y := by
  obtain ⟨Z,_,m⟩ := exists_min_image univ (charge G S K) ⟨∅,mem_univ _⟩
  exact ⟨_,fun _ => m _ (mem_univ _)⟩

def price (G : Graph V) (S : Finset V) (K : Edges V) :=
  charge G S K (least G S K).choose

theorem mono {A : Finset V} (G : Graph V) (u : A ⊆ S) (v : H ⊆ K) :
    price G A H ≤ price G S K := by
  apply ((least G A H).choose_spec (least G S K).choose).trans
  let Z := (least G S K).choose
  change charge G A H Z ≤ charge G S K Z
  rw [charge_eq,charge_eq]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have sub : keep H Z ⊆ keep K Z := filter_subset_filter _ v
  apply le_trans _ (sum_le_sum_of_subset sub (f:=fun e => (localSet G S (keep K Z) e).card))
  apply sum_le_sum
  intro e _
  apply card_le_card
  intro x hx
  obtain ⟨a,z,b,_,r⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨u a,z,b,_,r.mono sub⟩

variable {U : ℕ → Finset V} {R : ℕ → Edges V} {L : ℕ}

def result (G : Graph V) (U : ℕ → Finset V) (L : ℕ) :=
  rounding L (fun i => compute G (U i))

theorem bound (nested : Antitone U) (ok : Feasible (network G U nested) L R) :
    cost L (result G U L) ≤ 4*(hubBits V+1)*∑ i ∈ range L, price G (U i) (R i) := by
  let q := fun i => if i < L then (price G (U i) (R i):ℝ) else 0
  have pos : ∀ i, 0 ≤ q i := by
    intro i; unfold q; split <;> positivity
  have dec : Antitone q := by
    intro i j h
    by_cases a : j < L
    · simp only [q,ite_eq_left a,ite_eq_left (h.trans_lt a)]
      exact Nat.cast_le.mpr (mono G (nested h) (ok.2 i j h a))
    · simpa [q,a] using pos i
  have eq : ∑ i ∈ range L, q i = ↑(∑ i ∈ range L, price G (U i) (R i)) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun _ h => ite_eq_left (mem_range.mp h)
  have b := weighted dec pos L
  rw [eq] at b
  have w : ∑ k ∈ range (depth L), 2^k * price G (U (first k)) (R (first k)) ≤
      4*∑ i ∈ range L, price G (U i) (R i) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
    apply le_trans _ b
    apply sum_le_sum
    intro k hk
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,q,ite_eq_left (inside_round (mem_range.mp hk))]
    exact le_rfl
  unfold result rounding
  apply (propagate_cost ..).trans
  rw [show 4*(hubBits V+1) = (hubBits V+1)*4 by ring,mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ w)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [mul_left_comm (hubBits V+1)]
  exact Nat.mul_le_mul_left _ ((spec G _).2 _ (ok.1 _ (inside_round (mem_range.mp hk))) _)

theorem five (G : Graph V) (nested : Antitone U) (L : ℕ) :
    Feasible (network G U nested) L (result G U L) ∧
    ∀ R, Feasible (network G U nested) L R → ∀ Z : ℕ → Finset V,
      cost L (result G U L) ≤ 4*(hubBits V+1) * ∑ i ∈ range L,
        (Fintype.card V * (Z i).card + 4*levels G*participation G (U i) (R i) (Z i)) := by
  refine ⟨round_valid (fun i _ => (spec G (U i)).1),?_⟩
  intro R ok Z
  apply (bound nested ok).trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro i _
  rw [← charge_eq]
  exact (least G (U i) (R i)).choose_spec _

end
end MLWAS.Continuous.Cut

