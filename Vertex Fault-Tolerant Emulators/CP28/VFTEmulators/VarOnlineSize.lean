import VFTEmulators.VarSpanSize
namespace VFTEmulators.Inter
open Live Finset Length
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [protocol : PathRule V] [DecidableEq V] {k f d L : ℕ}
local notation "N" => Fintype.card V
local notation "Ω" => Length.Tape V d k

theorem var_onlineSize (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N)
    (hd : 0 < d) (df : 4*f ≤ d) (large : level N f k < d^k) :
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      (∀ t : Ω, Emulator X.G (selectedScan X.G X.W f k (32*k*d) d (full hd t))
        (undirected X.W) f (2*k-1)) ∧
      ∀ t ∉ E, (var_span X f (32*k*d) hd t).card ≤ limit k d N (logN N) ∧
        (selectedScan X.G X.W f k (32*k*d) d (full hd t)).card ≤ cap N k d := by
  have hl : N+1 ≤ 2^logN N := Nat.le_pow_clog (by decide) _
  have pl : 0 < logN N := Nat.clog_pos (by decide) (by omega)
  obtain ⟨E,rare,all⟩ := Record.var_simultaneous X (32*k*d) hd hf hl hk
  obtain ⟨F,prob,em,out⟩ := Length.var_lemma_3_2 X f (32*k*d) hd pk (by positivity)
    (B := 32*k) le_rfl (8*logN N)
  refine ⟨E ∪ F,combine rare prob hk,em,?_⟩
  intro t ht
  obtain ⟨g,h⟩ := not_or.mp (mt mem_union.mpr ht)
  have ok : var_Quiet X f (32*k*d) hd t (logN N) :=
    all t g _ (Dual.graph_order (var_span X f (32*k*d) hd t))
  have size := var_spanner pk hf df pl hl large ok
  obtain ⟨inc,le⟩ := out t h
  refine ⟨size,(card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add size
    (le.trans (sum_le_sum ?_))))⟩
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size)) _)
end
end VFTEmulators.Inter
