import OnlineReachabilityPreservers.ShoalWeak
import OnlineReachabilityPreservers.ShoalRank
import OnlineReachabilityPreservers.SeatRisk

/-! The three layers correspond to a pure start, the direct terminal,
and the first position of the repeated path's earlier step. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shoal
open Finset River MixedBlock Delta
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
abbrev Pos (n p : ℕ) := Fin p × Fin n

noncomputable def marks (rows : Fin p → List (Fin n)) (W : ℕ) (P : Fin p) : Finset (Fin n) :=
  univ.filter fun x => P ∈ column rows W x

def Inlet (rows : Fin p → List (Fin n)) (W : ℕ) (x i : Pos n p) : Prop :=
  x.1 = i.1 ∧ x.1 ∈ column rows W x.2 ∧ ¬Landing rows W x.2 x.1 ∧
  Before rows x.1 x.2 i.2 ∧ (rows x.1).idxOf x.2/W = (rows x.1).idxOf i.2/W

def Outlet (rows : Fin p → List (Fin n)) (W : ℕ) (i y : Pos n p) : Prop :=
  i.1 ∈ column rows W i.2 ∧ Seat.Contact rows W i.2 i.1 y.1 ∧
  DoubleTurn rows W i.2 i.1 y.1 ∧ ∃ a b, Turn rows W (marks rows W) y.1 a b y.2 i.2 ∧
    earliest rows y.1 b ≤ (rows y.1).idxOf y.2 ∧ (rows y.1).idxOf i.2 ≤ earliest rows y.1 a

abbrev Pack (rows : Fin p → List (Fin n)) (W : ℕ) :=
  Flow (Inlet rows W) (Outlet rows W)

theorem cut_clear {A B C : Finset (Pos n p)}
    (cut : Cut (Inlet rows W) (Outlet rows W) A B C)
    (sub : ∀ P, ∀ x ∈ T P, P ∈ column rows W x)
    (off : ∀ P, ∀ x ∈ T P, (P,x) ∉ A ∪ B ∪ C) :
    Clear rows W T := by
  intro R s t P a b v start finish st same pure contact dub turn
  by_contra missing
  have left : Inlet rows W (R,s) (R,t) := ⟨rfl,sub R s start,pure,st,same⟩
  have mark (x) (h : x ∈ T P) : x ∈ marks rows W P :=
    mem_filter.mpr ⟨mem_univ _,sub _ x h⟩
  obtain ⟨ma,mb,mv,mt⟩ := turn.marked
  have lift : Turn rows W (marks rows W) P a b v t :=
    ⟨⟨mark a ma,mark b mb,mark v mv,mark t mt⟩,turn.high,turn.low,turn.highEq,
      turn.lowEq,turn.gap,turn.returnPath⟩
  obtain ⟨l,_,r⟩ := inversion turn missing
  have right : Outlet rows W (R,t) (P,v) :=
    ⟨sub R t finish,contact,dub,a,b,lift,l,r⟩
  rcases cut left right with h|h|h
  · exact off R s start (mem_union_left _ (mem_union_left _ h))
  · exact off R t finish (mem_union_left _ (mem_union_right _ h))
  exact off P v mv (mem_union_right _ h)

theorem pack_risk {K} (pack : Pack rows W K) :
    K.card ≤ Seat.count rows W := by
  classical
  obtain ⟨f,g,_,_,paths⟩ := pack
  let S (t) := (column rows W t).filter (Seat.Risk rows W t)
  have on (i : K) : i.val.1 ∈ S i.val.2 := by
    obtain ⟨⟨eq,cs,pure,st,same⟩,ct,contact,dub,a,b,turn,_,_⟩ := paths i
    rw [eq] at cs pure st same
    have mt := (mem_filter.mp turn.marked.2.2.2).2
    exact mem_filter.mpr ⟨ct,⟨_,cs,st,same,pure⟩,
      ⟨_,mem_filter.mpr ⟨mt,dub.landing ct⟩⟩,_,contact⟩
  have total : (univ.sigma S).card = Seat.count rows W := card_sigma _ _
  rw [← total]
  let embed : Pos n p → (Σ _ : Fin n, Fin p) := fun i => ⟨i.2,i.1⟩
  apply card_le_card_of_injOn embed
  · exact fun i h => mem_sigma.mpr ⟨mem_univ _,on ⟨i,h⟩⟩
  intro i _ j _ eq
  exact Prod.ext (congrArg (fun e : Σ _ : Fin n, Fin p => e.snd) eq) (congrArg Sigma.fst eq)

end OnlineReachabilityPreservers.Shoal
