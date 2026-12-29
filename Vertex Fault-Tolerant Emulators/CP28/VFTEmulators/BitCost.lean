import VFTEmulators.Binary
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V} {W : Sym2 V → ℝ≥0∞}
    {k f d : ℕ} {s : Ledger V}
local notation "N" => Fintype.card V

def bitBound (n f k : ℕ) :=
  let g := 4*k*f
  let r := 4*g+(n+1)*(quotaScale k g+1)
  n*n*(2*k)+(16*k*r)*(k-1)

theorem power_cap (a b t : ℕ) : a*b^t+1 ≤ 2^(a+b*t) := by
  rw [pow_add,pow_mul]
  have pa : a < 2^a := Nat.lt_two_pow_self
  have pb : b^t ≤ (2^b)^t := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  exact (Nat.mul_le_mul_left _ pb).trans_lt (Nat.mul_lt_mul_of_pos_right pa (by positivity))

theorem bit_cost (good : Good G f k (coverScale N f k) s) (hk : 0 < k) :
    bits s.2 ≤ bitBound N f k := by
  let d := coverScale N f k
  have bd : d ≤ 4*(4*k*f)+(N+1)*(quotaScale k (4*k*f)+1) := scale_polynomial _ _ hk
  apply Nat.clog_le_of_le_pow
  apply (local_pool good.1).trans
  rw [← mul_assoc 2,← mul_assoc]
  apply (power_cap ..).trans
  have m := graph_order s.1.toFinset
  unfold bitBound
  dsimp only
  unfold d at bd
  gcongr

theorem draw_cost (good : Good G f k (coverScale N f k) s)
    (hf : 0 < f) (hk : 0 < k) (hn : 0 < N) :
    s.1.toFinset.card + (2*batch s.2 (f*coverScale N f k^(k-1))) * rounds N f ≤
      2*generalCap N (4*k*f) k := by
  let d := coverScale N f k
  obtain ⟨hd,sc⟩ := (generalScale_exact N (4*k*f) hk).1
  have pos : f ≤ 4*k*f := Nat.le_mul_of_pos_left _ (by positivity)
  have big : 0 < d := by unfold d coverScale; omega
  have ins : s.1.toFinset.card ≤ 8*k*d*N := good.size hf hk hn hd sc
  have budget : batch s.2 (f*d^(k-1))*rounds N f ≤ addedCap N (8*k*d*N) (4*k*f) k := by
    apply (pool_budget (f := f) big (local_pool good.1)).trans
    unfold addedCap
    exact Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ ins) 1) pos)
  rw [mul_assoc 2]
  change _ + 2*(batch s.2 (f*d^(k-1))*rounds N f) ≤ 2*(8*k*d*N+addedCap N (8*k*d*N) (4*k*f) k)
  omega

omit [Fintype V] [DecidableEq V] in
theorem fallback (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f : ℕ) (hk : 0 < k) :
    Emulator G G (undirected W) f (2*k-1) := by
  have pos : 1 ≤ 2*k-1 := by omega
  apply of_edges pos
  intro F _ x y hx hy g
  exact (edge _ hx hy g).trans ((edge _ hx hy g).trans
    (le_mul_of_one_le_left zero_le (by exact_mod_cast pos)))

/-- Branch on the input size before sampling. Every token order is allowed.
The work component charges table and path scans as specified by execute. -/
theorem binary_run (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hn : 0 < N) :
    let cap := 2*generalCap N (4*k*f) k
    if G.card ≤ cap then Emulator G G (undirected W) f (2*k-1)
    else
      let d := coverScale N f k
      let r := run G W f k d
      let T := f*d^(k-1)
      let C := r.1.2
      let Ω := BitTape C T (rounds N f)
      r.2 ≤ polynomial N f k ∧
      bits C ≤ bitBound N f k ∧
      2*batch C T * rounds N f ≤ N*N ∧
      ∀ σ : Order C, ∃ B : Finset Ω, (N+1)^(3*f)*B.card ≤ Fintype.card Ω ∧
        (∀ a : Ω, (output r.1.1.toFinset σ T (rounds N f) a).card ≤ cap) ∧
        ∀ a ∉ B, Emulator G (output r.1.1.toFinset σ T (rounds N f) a)
          (undirected W) f (2*k-1) := by
  intro cap
  split
  · exact fallback G W f hk
  rename_i small
  let d := coverScale N f k
  obtain ⟨eq,work⟩ := implementation G W f hk
  obtain ⟨good,ready,_⟩ := scan_valid G W f d hk
  have budget := draw_cost good hf hk hn
  refine ⟨work,?_⟩
  rw [eq]
  refine ⟨bit_cost good hk,(Nat.le_add_left _ _).trans
    (budget.trans ((lt_of_not_ge small).le.trans (graph_order G))),?_⟩
  intro σ
  have hd := (generalScale_exact N (4*k*f) hk).1.1
  have pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  obtain ⟨B,hp,size,ok⟩ := binary_sample σ (by omega) (Nat.mul_pos hf (pow_pos pos _)) hf ready
  exact ⟨B,hp,fun a => (size a).trans budget,ok⟩

end
end VFTEmulators.Dual
