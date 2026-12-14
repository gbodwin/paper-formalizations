import OnlineReachabilityPreservers.ShorePalette

/-! Count distances in whole blocks. A profile concerns the most distant
return in each direction, even if many shorter returns also exist. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings LastArc Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i j a : Fin p} {x y z w v : Fin n}

def Jump (src : Family n p) (i : Fin p) (v w : Fin n) (b c : Fin p) (u : Fin n) :=
  b ≠ c ∧ b ≠ i ∧ c ≠ i ∧ Before src b v u ∧ Before src c u w

def Reach (src : Family n p) (W : ℕ) (i : Fin p) (v w : Fin n) (d : ℕ) :=
  v ∈ src i ∧ w ∈ src i ∧ block src W i w + d ≤ block src W i v ∧
    ∃ b c u, Jump src i v w b c u

structure Fits (src : Family n p) (W : ℕ) (i : Fin p) (x : Fin n) (l r : ℕ) : Prop where
  left : ∃ w, Reach src W i x w (2^l)
  right : r = 0 ∨ ∃ v, Reach src W i v x (2^r)
  leftCap : ∀ w, ¬ Reach src W i x w (2^(l+1))
  rightCap : ∀ v, ¬ Reach src W i v x (2^(r+1))

/-- The two auxiliary labels are unavailable in the selected rows. -/
def Spare (src rows : Family n p) (i : Fin p) (v w : Fin n) :=
  ∃ b c u, Jump src i v w b c u ∧ rows b = [] ∧ rows c = []

structure Backups (src rows : Family n p) (W : ℕ) (i : Fin p) (x : Fin n) (l r : ℕ) : Prop where
  left : ∃ w, w ∈ src i ∧ block src W i w + 2^l ≤ block src W i x ∧ Spare src rows i x w
  right : r = 0 ∨ ∃ v, v ∈ src i ∧ block src W i x + 2^r ≤ block src W i v ∧ Spare src rows i v x

theorem spares {l r : ℕ} (fit : Fits src W i x l r) :
    ∃ F : Finset (Fin p), i ∉ F ∧ F.card ≤ 4 ∧
      ∀ rows : Family n p, (∀ j ∈ F, rows j = []) → Backups src rows W i x l r := by
  obtain ⟨w,_,on,lo,b,c,u,h⟩ := fit.left
  rcases fit.right with zero | ⟨v,mem,_,hi,B,C,U,H⟩
  · refine ⟨{b,c},by simp [h.2.1.symm,h.2.2.1.symm],?_,?_⟩
    · have := card_insert_le b ({c} : Finset (Fin p))
      simp only [card_singleton] at this
      omega
    exact fun rows gone => ⟨⟨w,on,lo,b,c,u,h,gone b (by simp),gone c (by simp)⟩,.inl zero⟩
  refine ⟨{b,c,B,C},by simp [h.2.1.symm,h.2.2.1.symm,H.2.1.symm,H.2.2.1.symm],?_,?_⟩
  · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))
  exact fun rows gone => ⟨⟨w,on,lo,b,c,u,h,gone b (by simp),gone c (by simp)⟩,
    .inr ⟨v,mem,hi,B,C,U,H,gone B (by simp),gone C (by simp)⟩⟩

theorem reserve_both (ss : ∀ i, (rows i).Nodup) (l r : Fin p → Fin n → ℕ)
    (fit : ∀ i, ∀ x ∈ rows i, Fits src W i x (l i x) (r i x)) :
    ∃ out : Family n p, (∀ i, (out i).Sublist (rows i)) ∧ mass rows ≤ 16*mass out ∧
      ∀ i, ∀ x ∈ out i, Backups src out W i x (l i x) (r i x) := by
  have pick (i : Fin p) (x : Fin n) : ∃ F : Finset (Fin p), i ∉ F ∧ F.card ≤ 4 ∧
      ∀ out : Family n p, x ∈ rows i → (∀ j ∈ F, out j = []) →
        Backups src out W i x (l i x) (r i x) := by
    by_cases h : x ∈ rows i
    · obtain ⟨F,off,sz,ok⟩ := spares (fit i x h)
      exact ⟨F,off,sz,fun out _ => ok out⟩
    exact ⟨∅,by simp,by simp,fun _ m => (h m).elim⟩
  choose F off sz ok using pick
  obtain ⟨out,sub,keep,apart⟩ := cut_incidence Prod.fst ss (by decide : 0 < 4)
    (fun a => F a.1 a.2) (fun a => off _ _) (fun a => sz _ _)
  refine ⟨out,sub,keep,fun i x h => ok i x out ((sub i).subset h) ?_⟩
  exact fun j m => List.eq_nil_iff_forall_not_mem.mpr fun z hz => apart i x h j z hz m

end OnlineReachabilityPreservers.Shore
