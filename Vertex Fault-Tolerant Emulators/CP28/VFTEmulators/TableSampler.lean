import VFTEmulators.TokenScan
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k f : ℕ}
local notation "N" => Fintype.card V

def sampleCost (C : V × V → ℕ) (T r : ℕ) (a : BitTape C T r) :=
  ∑ i, ((scanWord C (a i).val).2 + bits C + 1)

def samplePoly (n f k : ℕ) := n*n*(4*(n*n)+1 + bitBound n f k + 1)

omit [DecidableEq V] in
theorem sample_work (C : V × V → ℕ) (T r : ℕ)
    (hd : 2*batch C T * r ≤ N*N) (hb : bits C ≤ bitBound N f k)
    (a : BitTape C T r) : sampleCost C T r a ≤ samplePoly N f k := by
  have h := sum_le_card_nsmul (univ : Finset (Fin (2*batch C T*r)))
    (fun i => (scanWord C (a i).val).2 + bits C + 1) (4*(N*N)+1+bitBound N f k+1)
    (fun i _ => Nat.add_le_add_right (Nat.add_le_add (scan_bound C _) hb) _)
  rw [card_fin,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ hd)

theorem table_run (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hn : 0 < N) :
    let cap := 2*generalCap N (4*k*f) k
    if G.card ≤ cap then Emulator G G (undirected W) f (2*k-1)
    else
      let d := coverScale N f k
      let r := run G W f k d
      let T := f*d^(k-1)
      let C := r.1.2
      let Ω := BitTape C T (rounds N f)
      ∃ B : Finset Ω, (N+1)^(3*f)*B.card ≤ Fintype.card Ω ∧
        ∀ a : Ω, r.2 + sampleCost C T (rounds N f) a ≤
            polynomial N f k + samplePoly N f k ∧
          (tableOutput C r.1.1.toFinset T (rounds N f) a).card ≤ cap ∧
          (a ∉ B → Emulator G (tableOutput C r.1.1.toFinset T (rounds N f) a)
            (undirected W) f (2*k-1)) := by
  intro cap
  have h := binary_run G W hf hk hn
  dsimp only at h
  split
  · rename_i small
    rw [ite_eq_left small] at h
    exact h
  rename_i big
  rw [ite_eq_right big] at h
  obtain ⟨work,bitsBound,count,h⟩ := h
  obtain ⟨B,p,sz,ok⟩ := h (tableOrder _)
  refine ⟨B,p,fun a => ⟨Nat.add_le_add work (sample_work _ _ _ count bitsBound a),?_⟩⟩
  rw [← output_eq]
  exact ⟨sz a,ok a⟩
end
end VFTEmulators.Dual
