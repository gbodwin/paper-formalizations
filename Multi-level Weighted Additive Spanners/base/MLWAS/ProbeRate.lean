import MLWAS.ProbeFive
namespace MLWAS.Continuous.Probe
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H F : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S : Finset V} {D : Trip G} {T : Finset (Trip G)}
  {q : ℕ}
variable {p : Move V} {J : Groups V}

variable {U : ℕ → Finset V} {R : ℕ → Edges V} {L : ℕ}

theorem tune (S : Finset V) :
    (width V:ℝ)*Real.sqrt S.card ≤ 2*Fintype.card V := by
  have h : (S.card:ℝ)*↑(1:ℕ) ≤ (1:ℝ)^2*Fintype.card V := by
    simpa using (Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ S))
  simpa [Cut.blockSize,width,one_add_one_eq_two] using
    Cut.square_rate (card_le_univ S) (by norm_num : (0:ℝ) ≤ 1) h

theorem rate (nested : Antitone U) (ok : Feasible (network G U nested) L R)
    (J : ℕ → Groups V) (r : ∀ i < L, Routes G (U i) (R i) (seed G U i) (J i))
    {A : ℝ} (w : (work G U L R J:ℝ)*Real.sqrt (U 0).card ≤ A*Fintype.card V*cost L R) :
    (cost L (output G U L):ℝ)*Real.sqrt (U 0).card ≤
      4*(2+overhead G*A)*Fintype.card V*cost L R := by
  have b := bill G U L J (R:=R) (fun i h => (ok.1 i h).1) r
  have k : cost L (seed G U) ≤ width V*cost L R :=
    (Nat.le_add_right ..).trans (budget nested ok)
  have c := mul_le_mul_of_nonneg_right (tune (U 0)) (Nat.cast_nonneg (α:=ℝ) (cost L R))
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
    (b.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right k _)))) (Real.sqrt_nonneg _)).trans
  push_cast
  linarith only [c,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) (overhead G))]

theorem five (G : Graph V) (nested : Antitone U) (L : ℕ) :
    Feasible (network G U nested) L (output G U L) ∧
    ∀ R, Feasible (network G U nested) L R →
      cost L (seed G U) + width V*(∑ i ∈ range L, (R i \ seed G U i).card) ≤ width V*cost L R ∧
      ∀ J : ℕ → Groups V, (∀ i < L, Routes G (U i) (R i) (seed G U i) (J i)) →
        cost L (output G U L) ≤ 4*(cost L (seed G U) + overhead G*work G U L R J) ∧
        ∀ A : ℝ, (work G U L R J:ℝ)*Real.sqrt (U 0).card ≤ A*Fintype.card V*cost L R →
          (cost L (output G U L):ℝ)*Real.sqrt (U 0).card ≤
            4*(2+overhead G*A)*Fintype.card V*cost L R := by
  refine ⟨valid G nested L,fun R ok => ⟨budget nested ok,fun J r => ⟨?_,fun _ w =>
    rate nested ok J r w⟩⟩⟩
  exact bill G U L J (fun i h => (ok.1 i h).1) r

omit [Fintype V] in
theorem forced_mono {A : Finset V} (G : Graph V) (s : A ⊆ S) :
    forced G A ⊆ forced G S := by
  intro e he
  obtain ⟨u,v⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨u,fun b => v ⟨b.1,fun x hx y hy => b.2 x (s hx) y (s hy)⟩⟩

omit [Fintype V] in
theorem exact (nested : Antitone U)
    (ok : ∀ i < L, Spans G (forced G (U i)) (2*G.W) (U i)) :
    Feasible (network G U nested) L (fun i => forced G (U i)) ∧
    ∀ R, Feasible (network G U nested) L R →
      cost L (fun i => forced G (U i)) ≤ cost L R := by
  refine ⟨⟨fun i h => ok i h,fun _ _ h _ => forced_mono G (nested h)⟩,?_⟩
  intro R v
  apply sum_le_sum
  intro i hi
  exact card_le_card (required (G:=G) (S:=U i) (v.1 i (mem_range.mp hi)))

end
end MLWAS.Continuous.Probe

