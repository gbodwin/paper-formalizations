import VFTEmulators.Separator
namespace VFTEmulators.Dual
open Finset Cover
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Graph V} {x y : V} {k : ℕ}
local notation "N" => Fintype.card V

def least (w : Resource V → ℕ) (A : SetR V) :=
  if h : A.Nonempty then (A.image w).min' (h.image w) else 0

/-- Bounded residual updates. Second projection counts DP row work, charging both arms. -/
def ascend (H : Graph V) (x y : V) (k : ℕ) :
    ℕ → (Resource V → ℕ) → SetR V × ℕ
  | 0, w => (zeroes w,0)
  | t+1,w =>
    let X := zeroes w
    let cost := ∑ q, probeWork H x y k X q
    match separate H x y k X with
    | none => (X,cost)
    | some A =>
      let next := ascend H x y k t (pay w A (least w A))
      (next.1,cost+next.2)

theorem ascend_run (ne : x ≠ y) (fresh : s(x,y) ∉ H) (k t : ℕ) (w : Resource V → ℕ)
    (fuel : (Cover.active w).card < t) :
    (∃ j, Run (family H x y k) w j (ascend H x y k t w).1) ∧
    (ascend H x y k t w).2 ≤ t * searchBound N k := by
  induction t generalizing w with
  | zero => omega
  | succ t ih =>
    rw [ascend,Nat.succ_mul,add_comm]
    have budget := search_work H x y k (zeroes w)
    cases eq : separate H x y k (zeroes w) with
    | none => exact ⟨⟨0,.done (no_violation eq)⟩,budget.trans (Nat.le_add_right _ _)⟩
    | some A =>
      obtain ⟨a,d⟩ := separated eq
      have h := nonempty ne fresh (in_family.mp a)
      have mem : least w A ∈ A.image w := by
        rw [least,dite_eq_left h]
        exact min'_mem _ _
      obtain ⟨i,hi,ei⟩ := mem_image.mp mem
      have low : ∀ b ∈ A, least w A ≤ w b := by
        intro b hb
        rw [least,dite_eq_left h]
        exact min'_le _ _ (mem_image_of_mem w hb)
      have pos : 0 < least w A := Nat.pos_of_ne_zero fun z =>
        disjoint_left.mp d hi (mem_filter.mpr ⟨mem_univ _,ei.trans z⟩)
      have found : ∃ i ∈ A, w i = least w A := ⟨_,hi,ei⟩
      obtain ⟨⟨j,r⟩,le⟩ := ih (pay w A (least w A))
        ((shrinking pos found).trans_le (Nat.lt_succ_iff.mp fuel))
      exact ⟨⟨j+1,.step a pos low found r⟩,Nat.add_le_add budget le⟩

def graphCover (H : Graph V) (x y : V) (k : ℕ) (w : Resource V → ℕ) :=
  ascend H x y k (N+N*N+1) w

def coverBound (n k : ℕ) := (n+n*n+1) * searchBound n k

theorem graph_certificate (ne : x ≠ y) (fresh : s(x,y) ∉ H) (k : ℕ)
    (w : Resource V → ℕ) :
    let out := graphCover H x y k w
    out.2 ≤ coverBound N k ∧ hitsAll (family H x y k) out.1 ∧
    ∀ T, hitsAll (family H x y k) T → ∑ i ∈ out.1, w i ≤ (2*k-1)*∑ i ∈ T, w i := by
  intro out
  have fuel : (Cover.active w).card < N+N*N+1 := by
    apply Nat.lt_succ_of_le
    simpa [Resource] using card_le_univ (Cover.active w)
  obtain ⟨⟨j,r⟩,le⟩ := ascend_run ne fresh k _ w fuel
  exact ⟨le,(run_certificate r (fun _ m => rank ne (in_family.mp m))).2⟩

end
end VFTEmulators.Dual
