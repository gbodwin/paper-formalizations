import OnlineReachabilityPreservers.RavelLocal

/-! Bounded off-parent support for one edge of a matching. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)} {i j : Fin p}
    {x y t : Fin n} {B : Finset (Fin p)}

def mute (rows : Fin p → List (Fin n)) (B : Finset (Fin p)) :=
  without rows Prod.fst B

theorem active (rows : Fin p → List (Fin n)) (off : i ∉ B) : mute rows B i = rows i := by
  simp [mute,without,off]

private theorem use_row (step : Before (mute rows B) j x y) : j ∉ B := by
  exact of_decide_eq_true (List.mem_filter.mp step.1).2

private theorem transfer {out : Fin p → List (Fin n)} (eq : out j = mute rows B j)
    (step : Before (mute rows B) j x y) : Before out j x y := by
  unfold SourceAudit.BeforeIn
  rw [eq]
  exact step

/-- At most two off-parent rows for each of four two-step witnesses.
Keeping these rows and the parent preserves this particular edge. -/
theorem Via.support (link : Via (mute rows B) i x y t) (on : i ∉ B) :
    ∃ S : Finset (Fin p), S.Nonempty ∧ S.card ≤ 8 ∧ i ∉ S ∧ Disjoint S B ∧
      ∀ out : Fin p → List (Fin n), out i = rows i → (∀ j ∈ S, out j = rows j) →
        Via out i x y t := by
  obtain ⟨v,w,⟨vx,R,T,z,ir,it,arc⟩,order,⟨yx,A,C,u,ia,ic,xu,uy⟩,yw,
    ⟨wx,E,F,b,ie,iff',xb,bw,fi⟩,⟨ty,G,H,c,ig,ih,yc,ct,hi⟩⟩ := link
  let S : Finset (Fin p) := {R,T,A,C,E,F,G,H}
  have onR : R ∉ B := by rcases arc with a|a <;> exact use_row a.1
  have onT : T ∉ B := by rcases arc with a|a <;> exact use_row a.2.1
  have live : ∀ j ∈ S, j ∉ B := by
    intro j hj
    simp only [S,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [onR,onT,use_row xu,use_row uy,use_row xb,use_row bw,use_row yc,use_row ct]
  refine ⟨S,⟨R,by simp [S]⟩,?_,?_,disjoint_left.mpr (fun {_} m => live _ m),?_⟩
  · unfold S
    repeat' (refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_))
    simp
  · simp [S,ir,it,ia,ic,ie,iff',ig,ih]
  intro out base same
  have at_i : out i = mute rows B i := base.trans (active rows on).symm
  have keep (j) (m : j ∈ S) : out j = mute rows B j := (same j m).trans (active rows (live j m)).symm
  refine ⟨v,w,⟨transfer at_i vx,R,T,z,ir,it,?_⟩,order.imp_right (transfer at_i),
    ⟨transfer at_i yx,A,C,u,ia,ic,transfer (keep A (by simp [S])) xu,transfer (keep C (by simp [S])) uy⟩,
    transfer at_i yw,⟨transfer at_i wx,E,F,b,ie,iff',transfer (keep E (by simp [S])) xb,
      transfer (keep F (by simp [S])) bw,fi⟩,⟨transfer at_i ty,G,H,c,ig,ih,
      transfer (keep G (by simp [S])) yc,transfer (keep H (by simp [S])) ct,hi⟩⟩
  rcases arc with ⟨a,b',lt⟩|⟨a,b',lt⟩
  · exact .inl ⟨transfer (keep R (by simp [S])) a,transfer (keep T (by simp [S])) b',lt⟩
  exact .inr ⟨transfer (keep R (by simp [S])) a,transfer (keep T (by simp [S])) b',lt⟩

end OnlineReachabilityPreservers.Ravel
