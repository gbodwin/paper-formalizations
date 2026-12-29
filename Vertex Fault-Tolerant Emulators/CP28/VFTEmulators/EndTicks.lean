import VFTEmulators.PriceTicks
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k f n : ℕ}
local notation "N" => Fintype.card V

def header (n : ℕ) := 8 * passTicks n
def preflight (n k steps : ℕ) := header n + steps + 128*(n+k+1)
def finishTicks (n l work : ℕ) := 4*passTicks n + 32*(l+1) + 64*width n*work

def weightedTicks (n f k : ℕ) :=
  preflight n k (1+scaleCeiling n f k*(2*k+16)) + scanTicks n f k +
    finishTicks n (bitBound n f k) (samplePoly n f k)

theorem skip_many (hk : 0 < k) (hf : n < f) : n*n ≤ maxEdges n f k := by
  have le := (generalScale_exact n (4*k*f) hk).1.1
  have l : f ≤ 4*k*f := Nat.le_mul_of_pos_left _ (by positivity)
  have v : n ≤ 8*k*generalScale n (4*k*f) k :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
  have := Nat.mul_le_mul_right n v
  unfold maxEdges generalCap
  dsimp only
  omega

def edgeLimit (n f k d : ℕ) :=
  let m := 8*k*d*n
  2*(m+addedCap n m (4*k*f) k)

theorem weighted_time (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hn : 0 < N) :
    let ok := G.card ≤ maxEdges N f k ∧ Emulator G G (undirected W) f (2*k-1)
    if N < k ∨ N < f then ok ∧ header N ≤ weightedTicks N f k
    else
      let d := parameters N f k
      let init := preflight N k d.2
      if G.card ≤ edgeLimit N f k d.1 then ok ∧ init ≤ weightedTicks N f k
      else
        let r := pricedScan G W f k d.1
        let T := f*d.1^(k-1)
        let C := r.1.2
        let Ω := BitTape C T (rounds N f)
        ∃ B : Finset Ω, (N+1)^(3*f)*B.card ≤ Fintype.card Ω ∧
          ∀ a : Ω, init + r.2 + finishTicks N (bits C) (sampleCost C T (rounds N f) a)
              ≤ weightedTicks N f k ∧
            (tableOutput C r.1.1.toFinset T (rounds N f) a).card ≤ maxEdges N f k ∧
            (a ∉ B → Emulator G (tableOutput C r.1.1.toFinset T (rounds N f) a)
              (undirected W) f (2*k-1)) := by
  intro ok
  split
  · rename_i big
    refine ⟨⟨(graph_order G).trans (big.elim (skip_large hf) (skip_many hk)),
      fallback G W f hk⟩,?_⟩
    unfold weightedTicks preflight
    omega
  rw [params N f hk]
  dsimp only
  split
  · rename_i small
    refine ⟨⟨small,fallback G W f hk⟩,?_⟩
    unfold weightedTicks
    omega
  rename_i big
  have h := binary_run G W hf hk hn
  dsimp only at h
  change ¬G.card ≤ 2*generalCap N (4*k*f) k at big
  rw [ite_eq_right big] at h
  obtain ⟨_,hb,hd,out⟩ := h
  obtain ⟨same,bound⟩ := pricedScan_eq G W f hk
  rw [same]
  obtain ⟨B,p,sz,ok'⟩ := out (tableOrder _)
  refine ⟨B,p,fun a => ⟨Nat.add_le_add (Nat.add_le_add_left bound _) ?_,?_⟩⟩
  · have := sample_work _ _ _ hd hb a
    unfold finishTicks
    gcongr
  rw [← output_eq]
  exact ⟨sz a,ok' a⟩

theorem layer_bits (h : List (Sym2 V)) (b q t : ℕ) (z : Key V) :
    get (layers h b q t) z + 1 ≤ 2^(1+b*(t+q)) := by
  obtain ⟨x,e,y⟩ := z
  rw [layers_count]
  apply le_trans _ (power_cap 1 b (t+q))
  apply Nat.add_le_add_right
  have a := sum_le_sum (s := univ) (fun u _ =>
    show (if visit h b x e ((List.ofFn (u : Fin (t+q) → Fin b)).take t) = some y then 1 else (0:ℕ)) ≤ 1
    from by split <;> decide)
  simpa [Fintype.card_fun] using a
end
end VFTEmulators.Dual
