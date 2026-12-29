import VFTEmulators.SpanSize
namespace VFTEmulators.Inter
open Live Finset Length
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k f d L : ℕ}

def logN (n : ℕ) := Nat.clog 2 (n+1)
def level (n f k : ℕ) := n*(2*((scale k (8*logN n) (logN n))^k*f^(k/2)))
def cap (n k d : ℕ) :=
  let m := limit k d n (logN n)
  m + ∑ i : Fin k, 2*(2*m*(32*k)^i.val+8*logN n)

local notation "N" => Fintype.card V
local notation "Ω" => Length.Tape V d k

omit [DecidableEq V] in
theorem combine {T : Type} [Fintype T] [DecidableEq T] {F E : Finset T}
    (a : 2^(9*logN N)*E.card ≤ Fintype.card T)
    (b : 2^(8*logN N)*F.card ≤ k*Fintype.card T) (hk : k ≤ N) :
    (N+1)^7*(E ∪ F).card ≤ Fintype.card T := by
  have hl : N+1 ≤ 2^logN N := Nat.le_pow_clog (by decide) _
  have g : 2^(8*logN N)*E.card ≤ Fintype.card T :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans a
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^logN N by positivity)
  calc
    _ ≤ 2^logN N*((2^logN N)^7*(E.card+F.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (card_union_le ..))
    _ = 2^(8*logN N)*E.card+2^(8*logN N)*F.card := by
      rw [← mul_assoc,← pow_succ',← pow_mul,mul_comm (logN N),mul_add]
    _ ≤ Fintype.card T+k*Fintype.card T := Nat.add_le_add g b
    _ ≤ _ := by rw [add_comm,← Nat.succ_mul k];exact Nat.mul_le_mul_right _ (by omega)

theorem onlineSize (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N)
    (hd : 0 < d) (df : 4*f ≤ d) (large : level N f k < d^k) :
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      (∀ t : Ω, Emulator X.G (algorithm2 X.G X.W f k (32*k*d) d (full hd t))
        (undirected X.W) f (2*k-1)) ∧
      ∀ t ∉ E, (span X f (32*k*d) hd t).card ≤ limit k d N (logN N) ∧
        (algorithm2 X.G X.W f k (32*k*d) d (full hd t)).card ≤ cap N k d := by
  have hl : N+1 ≤ 2^logN N := Nat.le_pow_clog (by decide) _
  have pl : 0 < logN N := Nat.clog_pos (by decide) (by omega)
  obtain ⟨E,rare,all⟩ := Record.simultaneous X (32*k*d) hd hf hl hk
  obtain ⟨F,prob,em,out⟩ := Length.lemma_3_2 X f (32*k*d) hd pk (by positivity)
    (B := 32*k) le_rfl (8*logN N)
  refine ⟨E ∪ F,combine rare prob hk,em,?_⟩
  intro t ht
  obtain ⟨g,h⟩ := not_or.mp (mt mem_union.mpr ht)
  have ok : Quiet X f (32*k*d) hd t (logN N) :=
    all t g _ (Dual.graph_order (span X f (32*k*d) hd t))
  have size := spanner pk hf df pl hl large ok
  obtain ⟨inc,le⟩ := out t h
  refine ⟨size,(card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add size
    (le.trans (sum_le_sum ?_))))⟩
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size)) _)
end
end VFTEmulators.Inter
