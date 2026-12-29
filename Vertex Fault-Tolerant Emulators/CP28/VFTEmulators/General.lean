import VFTEmulators.Exclusions

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : Graph V} {W : Sym2 V → ℝ≥0∞} {k d f τ n m : ℕ}

local notation "N" => Fintype.card V

theorem actual_funding {h : List (Sym2 V)} (hd : 0 < d) (hk : 0 < k)
    {F : Sym2 (BucketV (16*k*d) h) → Finset V}
    {pref : Sym2 (BucketV (16*k*d) h) → Ledger V}
    {ρ : Sym2 (BucketV (16*k*d) h) → ℕ}
    (low : LowPrefixes h (partitioned (16*k*d) h) (owner (16*k*d) h) G W ρ F pref f k d) :
    Funded (partitioned (16*k*d) h) (owner (16*k*d) h) ρ pref k d := by
  intro e he j hj jk uv A ends len before
  obtain ⟨rec0,pre,_,rank⟩ := low e he
  have inside : ∀ p ∈ A, ∀ a ∈ p, a ∈ partitioned (16*k*d) h := by
    intro p hp
    obtain ⟨x,y,t,_⟩ := ends p hp
    exact t.inside
  have base : d ≤ 16*k*d := Nat.le_mul_of_pos_left _ (by positivity)
  exact (Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left base (k-j))).trans
    (slot_capacity (hd.trans_le base) pre rec0 A ends (fun p hp a ha =>
      (rank a (inside p hp a ha)).mpr (before p hp a ha)) len hj jk)

theorem actual_selection [Nonempty V] {h : List (Sym2 V)} (hd : 0 < d) (hk : 0 < k)
    (ht : 0 < τ) (large : 16*k*k*f ≤ τ) (base : 4*k ≤ τ)
    {F : Sym2 (BucketV (16*k*d) h) → Finset V}
    {pref : Sym2 (BucketV (16*k*d) h) → Ledger V}
    {ρ : Sym2 (BucketV (16*k*d) h) → ℕ}
    (low : LowPrefixes h (partitioned (16*k*d) h) (owner (16*k*d) h) G W ρ F pref f k d)
    (record : GreedyRecord (partitioned (16*k*d) h) (owner (16*k*d) h) ρ F f k G W
      (fun e => (pref e).1.toFinset))
    (hw : Set.InjOn ρ ↑(partitioned (16*k*d) h)) :
    Selection (partitioned (16*k*d) h) (owner (16*k*d) h) ρ F k d τ := by
  have unique := partitioned_unique (16*k*d) h
  have money := actual_funding hd hk low
  exact ⟨_,_,exclusions_cover record hw,gate_quota hw unique money hd base ht,
    fun _ he => exclusions_few low hw unique money hd ht large base he,
    fun _ _ i => exclusions_nodes record hw i⟩

def quotaScale (k f : ℕ) := 16*k*k*f

theorem insertion_bound (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hn : 0 < N) (hd : 4*f ≤ d)
    (scale : N*quotaScale k f^(k/2) < d^k) :
    (amended G W f k d).1.toFinset.card ≤ 8*k*d*N := by
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨F,pref,rec0,low,hw,_,reduce⟩ := reduction_to_selection G W hf hk hd scale
  have base : 4*k ≤ quotaScale k f := by
    unfold quotaScale
    calc
      _ ≤ 16*k := by omega
      _ ≤ 16*k*k := Nat.le_mul_of_pos_right _ hk
      _ ≤ _ := Nat.le_mul_of_pos_right _ hf
  exact reduce (actual_selection (by omega) hk (by omega : 0 < quotaScale k f)
    le_rfl base low rec0 hw)

def scaleOK (n f k d : ℕ) := 4*f ≤ d ∧ n*quotaScale k f^(k/2) < d^k

theorem hasScale (n f k : ℕ) (hk : 0 < k) : ∃ d, scaleOK n f k d := by
  let q := n*quotaScale k f^(k/2)
  refine ⟨4*f+q+1,by omega,?_⟩
  exact lt_of_lt_of_le (by unfold q; omega) (Nat.le_self_pow (by omega : k ≠ 0) (4*f+q+1))

open scoped Classical in
def generalScale (n f k : ℕ) :=
  if hk : 0 < k then Nat.find (hasScale n f k hk) else 0

theorem generalScale_exact (n f : ℕ) (hk : 0 < k) :
    scaleOK n f k (generalScale n f k) ∧ ∀ d < generalScale n f k, ¬scaleOK n f k d := by
  classical
  rw [generalScale,dite_eq_left hk]
  exact ⟨Nat.find_spec (hasScale n f k hk),fun _ lt => Nat.find_min (hasScale n f k hk) lt⟩

def generalCap (n f k : ℕ) :=
  let m := 8*k*generalScale n f k*n
  m + addedCap n m f k

theorem randomized_general (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hn : 0 < N) :
    let d := generalScale N f k
    let result := amended G W f k d
    let Ω := Tape (Token result.2) (batch result.2 (f*d^(k-1))) (rounds N f)
    ∃ B : Finset Ω, (N+1)^(3*f)*B.card ≤ Fintype.card Ω ∧
      (∀ a : Ω, (augment result.1.toFinset a).card ≤ generalCap N f k) ∧
      (∀ a ∉ B, Emulator G (augment result.1.toFinset a) (undirected W) f (2*k-1)) ∧
      ∃ a, a ∉ B := by
  intro d result Ω
  obtain ⟨hd,scale⟩ := (generalScale_exact N f hk).1
  have ins := insertion_bound G W hf hk hn hd scale
  obtain ⟨B,small,size,stretch,good⟩ := amended_guarantee G W hf hk
    (by omega : 0 < generalScale N f k) hn
  refine ⟨B,small,fun a => (size a).trans ?_,stretch,good⟩
  unfold generalCap addedCap
  dsimp only
  gcongr

theorem theorem_1_1 (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hn : 0 < N) :
    ∃ H : Graph V, Emulator G H (undirected W) f (2*k-1) ∧ H.card ≤ generalCap N f k := by
  obtain ⟨_,_,size,stretch,a,ha⟩ := randomized_general G W hf hk hn
  exact ⟨_,stretch a ha,size a⟩

end
end VFTEmulators
