import VFTEmulators.Operations
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V} {W : Sym2 V → ℝ≥0∞}
    {k f d : ℕ} {s : Ledger V}
local notation "N" => Fintype.card V

/-- At each demand use endpoint table counts. Retain only the ordered spanner history. -/
def execute (f k d : ℕ) : List (Sym2 V) → List (Sym2 V) → List (Sym2 V) × ℕ
  | [],h => (h,tabWork h (16*k*d) k)
  | e::es,h =>
    let a := dpStep f k d h e
    let r := execute f k d es a.1
    (r.1,tabWork h (16*k*d) k+a.2+r.2)

theorem execute_ok (hk : 0 < k) (h : Good G f k d s) (es : List (Sym2 V))
    (inp : ∀ e ∈ es, e ∈ G) (nd : es.Nodup) (order : es.Pairwise fun a b => W a ≤ W b)
    (init : ∀ a ∈ s.1.toFinset, ∀ e ∈ es, a ≠ e ∧ W a ≤ W e) :
    let r := execute f k d es s.1
    r.1 = (loop f k d es s).1.1 ∧
    r.2 ≤ (es.length+1)*chargeBound N (16*k*d) k + es.length * coverBound N k := by
  induction es generalizing s with
  | nil => exact ⟨rfl,by simpa [execute] using tab_work h.2.2.1 (16*k*d) k⟩
  | cons e es ih =>
    obtain ⟨miss,dup⟩ := List.nodup_cons.mp nd
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    have fresh : e ∉ s.1.toFinset := fun mem => (init _ mem _ (by simp)).1 rfl
    obtain ⟨good,_,_,_,sub,work⟩ := step_valid hk h (inp e (by simp)) fresh
      (fun a ha => (init a ha e (by simp)).2)
    obtain ⟨same,total⟩ := ih good (fun a m => inp a (List.mem_cons_of_mem _ m))
      dup tail (by
        intro a m b hb
        rcases mem_insert.mp (sub m) with rfl|u
        · exact ⟨fun eq => miss (eq.symm ▸ hb),first b hb⟩
        exact init a u b (List.mem_cons_of_mem _ hb))
    simp only [execute,dpStep_eq h,loop,List.length_cons]
    refine ⟨same,?_⟩
    have ct := tab_work h.2.2.1 (16*k*d) k
    rw [Nat.succ_mul (es.length+1) (chargeBound ..),Nat.succ_mul es.length (coverBound ..)]
    omega

def run (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f k d : ℕ) : Ledger V × ℕ :=
  let r := execute f k d (schedule G W) []
  (recompute r.1 k d,r.2)

def polynomial (n f k : ℕ) :=
  let g := 4*k*f
  let r := 4*g+(n+1)*(quotaScale k g+1)
  (n*n+1)*chargeBound n (16*k*r) k + n*n*coverBound n k

theorem implementation (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f : ℕ) (hk : 0 < k) :
    let d := coverScale N f k
    let r := run G W f k d
    r.1 = (greedyCover G W f k d).1 ∧ r.2 ≤ polynomial N f k := by
  intro d r
  have start : Good G f k d ([],0) := ⟨.start,by simp,by simp,by simp⟩
  obtain ⟨ord,nd,mem⟩ := ordered G W
  obtain ⟨eq,le⟩ := execute_ok hk start (schedule G W) (fun e => (mem e).mp) nd ord (by simp)
  have len : (schedule G W).length ≤ N*N := by simpa [schedule] using graph_order G
  change (execute f k d (schedule G W) []).1 = (greedyCover G W f k d).1.1 at eq
  constructor
  · change recompute _ _ _ = _
    unfold recompute
    rw [eq,correct_dp (scan_valid G W f d hk).1]
  apply le.trans
  have bd : d ≤ 4*(4*k*f)+(N+1)*(quotaScale k (4*k*f)+1) := scale_polynomial _ _ hk
  unfold polynomial chargeBound
  dsimp only
  gcongr

theorem weighted_run (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hn : 0 < N) :
    let d := coverScale N f k
    let r := run G W f k d
    let Ω := Tape (Token r.1.2) (batch r.1.2 (f*d^(k-1))) (rounds N f)
    r.2 ≤ polynomial N f k ∧
    ∃ B : Finset Ω, (N+1)^(3*f)*B.card ≤ Fintype.card Ω ∧
      (∀ a : Ω, (augment r.1.1.toFinset a).card ≤ generalCap N (4*k*f) k) ∧
      (∀ a ∉ B, Emulator G (augment r.1.1.toFinset a) (undirected W) f (2*k-1)) ∧
      ∃ a, a ∉ B := by
  obtain ⟨eq,work⟩ := implementation G W f hk
  refine ⟨work,?_⟩
  rw [eq]
  exact (randomized_cover G W hf hk hn).2

end
end VFTEmulators.Dual
