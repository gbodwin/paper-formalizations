import VFTEmulators.Chronology
import VFTEmulators.Partition
import VFTEmulators.Thresholds

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V B : Type*} [DecidableEq V] {G : Graph V} {J : Graph B}
    {W : Sym2 V → ℝ≥0∞} {k d f τ : ℕ} {π : B → V}
    {ρ : Sym2 B → ℕ} {F : Sym2 B → Finset V}
    {H : Sym2 B → Graph V} {P : Sym2 B → Fin k → Finset (Finset V)}

omit [DecidableEq V] in
theorem record_loopfree (h : GreedyRecord J π ρ F f k G W H) : LoopFree J := by
  intro x y he eq
  have ne := (h.input_edge _ he).1
  apply ne
  rcases Sym2.eq_iff.mp (orient_eq s(x,y)) with a|a <;>
    rw [leftEnd,rightEnd,a.1,a.2,eq]

theorem record_clean (h : GreedyRecord J π ρ F f k G W H)
    (few : ∀ e ∈ J, ∀ j, 4*k*(P e j).card ≤ d^j.val)
    (nodes : ∀ e ∈ J, ∀ j, ∀ S ∈ P e j, S.card = 2+j.val) :
    CleanBounds J π F P f d := by
  have two : ∀ e ∈ J, (parents π e).card = 2 := by
    intro e he
    change ({leftEnd π e,rightEnd π e} : Finset V).card = 2
    simp [(h.input_edge e he).1]
  refine ⟨two,fun e he => (h.witness e he).1,?_,few,?_⟩
  · intro e he
    obtain ⟨_,x,y,_⟩ := h.witness e he
    apply disjoint_left.mpr
    intro v hv m
    rcases mem_insert.mp m with rfl|m
    · exact x hv
    rw [mem_singleton.mp m] at hv
    exact y hv
  intro e he j S mem
  rw [two e he]
  exact nodes e he j S mem

variable [DecidableEq B]

def Selection (J : Graph B) (π : B → V) (ρ : Sym2 B → ℕ)
    (F : Sym2 B → Finset V) (k d τ : ℕ) :=
  ∃ (P : Sym2 B → Fin k → Finset (Finset V)) (accept : List (Sym2 B) → Prop),
    Covers J π ρ F P accept ∧ WithinQuota J π ρ F k τ accept ∧
    (∀ e ∈ J, ∀ j, 4*k*(P e j).card ≤ d^j.val) ∧
    (∀ e ∈ J, ∀ j, ∀ S ∈ P e j, S.card = 2+j.val)

variable [Fintype V]
local notation "N" => Fintype.card V

def LowPrefixes (h : List (Sym2 V)) (J : Graph B) (π : B → V) (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (ρ : Sym2 B → ℕ) (F : Sym2 B → Finset V) (pref : Sym2 B → Ledger V)
    (f k d : ℕ) :=
  ∀ e ∈ J, Recorded G (undirected W) f (2*k-1) (f*d^(k-1))
      (localCharges (16*k*d) k) (pref e) ∧
    (pref e).1 <+: h ∧
    mass G (pref e).1.toFinset (undirected W) (pref e).2 (2*k-1) (F e)
      (leftEnd π e) (rightEnd π e) < f*d^(k-1) ∧
    ∀ b ∈ J, (projectEdge π b ∈ (pref e).1 ↔ ρ b < ρ e)

theorem reduction_to_selection (G : Graph V) (W : Sym2 V → ℝ≥0∞)
    (hf : 0 < f) (hk : 0 < k) (hd : 4*f ≤ d) (scale : N*τ^(k/2) < d^k) :
    let h := (amended G W f k d).1
    let J := partitioned (16*k*d) h
    let π := owner (16*k*d) h
    let ρ := historyRank π h
    ∃ (F : Sym2 (BucketV (16*k*d) h) → Finset V)
      (pref : Sym2 (BucketV (16*k*d) h) → Ledger V),
      GreedyRecord J π ρ F f k G W (fun e => (pref e).1.toFinset) ∧
      LowPrefixes h J π G W ρ F pref f k d ∧ Set.InjOn ρ ↑J ∧
      Set.InjOn (projectEdge π) ↑J ∧
      (Selection J π ρ F k d τ → h.toFinset.card ≤ 8*k*d*N) := by
  intro h J π ρ
  let a := localCharges (16*k*d) k (V := V)
  obtain ⟨F,pref,record,low⟩ := lifted_records (G := G) (W := W) (f := f)
    (k := k) (T := f*d^(k-1)) (a := a) π J (amended G W f k d) rfl (partitioned_mem (16*k*d) h)
  have hw : Set.InjOn ρ ↑J := partitioned_rank ..
  have unique : Set.InjOn (projectEdge π) ↑J := partitioned_unique ..
  refine ⟨F,pref,record,low,hw,unique,?_⟩
  rintro ⟨P,accept,cv,quota,few,nodes⟩
  have nd := (chronological G W f (2*k-1) (f*d^(k-1)) a).1
  have eq : J.card = h.toFinset.card := partitioned_size ..
  have size : 16*k*d*Fintype.card (BucketV (16*k*d) h) ≤ 2*J.card + 16*k*d*N := by
    rw [eq]
    exact bucket_bound _ _ nd
  rw [← eq]
  exact lemma_3_4 ⟨0,by omega⟩ hk hd (record_clean record few nodes) (record_loopfree record)
    hw size record cv unique quota scale

end
end VFTEmulators
