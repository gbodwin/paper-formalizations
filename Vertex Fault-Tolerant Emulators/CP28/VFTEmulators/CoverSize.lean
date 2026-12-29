import VFTEmulators.ArmCount
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V B : Type*} [DecidableEq V] [Fintype V] {G : Graph V} {J : Graph B}
    {k f d τ : ℕ} {s : Ledger V}
local notation "N" => Fintype.card V

theorem Good.lift (good : Good G f k d s) (π : B → V)
    (lift : ∀ e ∈ J, projectEdge π e ∈ s.1) :
    ∃ (F : Sym2 B → Finset V) (pref : Sym2 B → Ledger V),
      GreedyRecord J π (historyRank π s.1) F (4*k*f) k G (ones V)
        (fun e => (pref e).1.toFinset) ∧
      Low s.1 J π G (historyRank π s.1) F pref (4*k*f) k d := by
  have choose : ∀ e ∈ J, ∃ (u : Ledger V) (F : Finset V) (r : List (Sym2 V)),
      s.1 = u.1 ++ projectEdge π e :: r ∧
      Recorded G unitW (4*k*f) (2*k-1) (bound G k d) (localCharges (16*k*d) k) u ∧
      Adj G (leftEnd π e) (rightEnd π e) ∧
      forces G u.1.toFinset unitW (4*k*f) (2*k-1) (leftEnd π e) (rightEnd π e) F ∧
      ∑ p ∈ feasible u.1.toFinset F (leftEnd π e) (rightEnd π e) k, u.2 p < 4*k*f*d^(k-1) := by
    intro e he
    obtain ⟨g,u,r,F,eq,rec0,force,lt⟩ := good.2.2.2 _ _ (lift e he)
    exact ⟨u,F,r,eq,rec0,g,force,lt⟩
  choose! u F r info using choose
  have priorEdge : ∀ e ∈ J, ∀ b ∈ J, (projectEdge π b ∈ (u e).1 ↔
      historyRank π s.1 b < historyRank π s.1 e) := by
    intro e he b _
    have nd := good.2.2.1
    unfold historyRank
    rw [(info e he).1] at nd ⊢
    exact (idx_prefix _ _ _ _ nd).symm
  refine ⟨F,u,⟨fun e he => (info e he).2.2.2.1,fun e he => (info e he).2.2.1,?_⟩,
    fun e he => ⟨(info e he).2.1,⟨_,(info e he).1.symm⟩,(info e he).2.2.2.2,priorEdge e he⟩⟩
  intro e he b hb lt
  exact ⟨⟨(info b hb).2.2.1.1,List.mem_toFinset.mpr ((priorEdge e he b hb).mpr lt)⟩,le_rfl⟩

theorem Good.size (good : Good G f k d s) (hf : 0 < f) (hk : 0 < k) (hn : 0 < N)
    (hd : 4*(4*k*f) ≤ d) (scale : N*quotaScale k (4*k*f)^(k/2) < d^k) :
    s.1.toFinset.card ≤ 8*k*d*N := by
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  let h := s.1
  let J := partitioned (16*k*d) h
  let π := owner (16*k*d) h
  let ρ := historyRank π h
  have hw : Set.InjOn ρ ↑J := partitioned_rank ..
  have unique : Set.InjOn (projectEdge π) ↑J := partitioned_unique ..
  obtain ⟨F,pref,record,low⟩ := good.lift π (J := J) (partitioned_mem (16*k*d) h)
  have pos : 0 < 4*k*f := by positivity
  have base : 4*k ≤ quotaScale k (4*k*f) := by
    unfold quotaScale
    exact (show 4*k ≤ 16*k by omega).trans ((Nat.le_mul_of_pos_right _ hk).trans
      (Nat.le_mul_of_pos_right _ pos))
  obtain ⟨P,accept,cv,quota,few,nodes⟩ := actual_selection (by omega) hk
    (by omega : 0 < quotaScale k (4*k*f)) le_rfl base low record hw
  have eq : J.card = s.1.toFinset.card := partitioned_size ..
  have size : 16*k*d*Fintype.card (BucketV (16*k*d) h) ≤ 2*J.card + 16*k*d*N := by
    rw [eq]
    exact bucket_bound _ _ good.2.2.1
  rw [← eq]
  exact lemma_3_4 ⟨0,by omega⟩ hk hd (record_clean record few nodes) (record_loopfree record)
    hw size record cv unique quota scale

def coverScale (n f k : ℕ) := generalScale n (4*k*f) k

theorem randomized_cover (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hn : 0 < N) :
    let d := coverScale N f k
    let r := greedyCover G W f k d
    let Ω := Tape (Token r.1.2) (batch r.1.2 (f*d^(k-1))) (rounds N f)
    r.2 ≤ G.card*coverBound N k ∧
    ∃ B : Finset Ω, (N+1)^(3*f)*B.card ≤ Fintype.card Ω ∧
      (∀ a : Ω, (augment r.1.1.toFinset a).card ≤ generalCap N (4*k*f) k) ∧
      (∀ a ∉ B, Emulator G (augment r.1.1.toFinset a) (undirected W) f (2*k-1)) ∧
      ∃ a, a ∉ B := by
  intro d r Ω
  obtain ⟨good,ready,work⟩ := scan_valid G W f d hk
  obtain ⟨hd,scale⟩ := (generalScale_exact N (4*k*f) hk).1
  have pos : f ≤ 4*k*f := Nat.le_mul_of_pos_left _ (by positivity)
  have big : 0 < d := by unfold d coverScale; omega
  have ins : r.1.1.toFinset.card ≤ 8*k*d*N := good.size hf hk hn hd scale
  obtain ⟨B,hp,size,ok,existsA⟩ := randomized_deferred (by omega)
    (Nat.mul_pos hf (pow_pos big _)) hf hn ready
  refine ⟨work,B,hp,fun a => (size a).trans (Nat.add_le_add ins ?_),ok,existsA⟩
  apply (pool_budget (f := f) big (local_pool good.1)).trans
  unfold addedCap
  change _ ≤ (8*k*d*N*(2*(k*(16*k)^(k-1)))+1+4*k*f)*(6*Nat.clog 2 (N+1))
  exact Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ins) 1) pos)

end
end VFTEmulators.Dual
