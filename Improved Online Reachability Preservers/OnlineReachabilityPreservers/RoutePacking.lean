import OnlineReachabilityPreservers.DescendingRoutes
import OnlineReachabilityPreservers.ShoreWeightedCleaning

/-! Two families of ordered pairs indexed by incidences. A common deletion
must make each family a packing outside the direct comparisons. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M r : ℕ} {src paths : Family n p}
local notation "Positions" => Finset (Fin p × Fin n)

/-- The first step may cross arbitrarily many blocks on the later row. -/
def descending (src : Family n p) (W : ℕ) (x z : Fin n) (t : Fin p × Fin n) :=
  t.2 = z ∧ ∃ (i : Fin p) (y : Fin n), t.1 < i ∧ Before src i x y ∧ opening src W y t

/-- Each kind of route uses its own copy of the ordered pairs.
A position is retained or dropped for both kinds together. -/
structure Packed (src : Family n p) (W : ℕ) (A : Positions) : Prop where
  forward_clear : ∀ x t, t ∈ A → opening src W x t → Disjoint (direct src x) (tails src t)
  forward_unique : ∀ x z t u, t ∈ A → u ∈ A → opening src W x t → opening src W x u →
    z ∈ tails src t → z ∈ tails src u → t = u
  descending_clear : ∀ x z t, t ∈ A → descending src W x z t → z ∉ direct src x
  descending_unique : ∀ x z t u, t ∈ A → u ∈ A → descending src W x z t →
    descending src W x z u → t = u

theorem packed_of_turn (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (A : Positions)
    (go : ∀ t ∈ A, CanPlay (turnRole src src W false) 4 t.1 t.2) : Packed src W A := by
  classical
  have strong {t : Fin p × Fin n} {x : Fin n} (on : t ∈ A) (o : opening src W x t) :
      StrongStep src t.1 x t.2 :=
    strong_local ss (fun _ => List.Sublist.refl _) (go t on) o.1 o.2
  constructor
  · exact fun _ _ h e => direct_clear free one (strong h e)
  · intro x z t u ht hu a b tz uz
    obtain ⟨j,tj,yz⟩ := (mem_filter.mp tz).2
    obtain ⟨l,ul,wz⟩ := (mem_filter.mp uz).2
    have eq := strong_middle free (fun {_ _ _ _} ne l m h k => one ne l m h k) tj ul (strong ht a) yz (strong hu b) wz
    refine Prod.ext ?_ eq
    by_contra diff
    exact listBefore_ne a.1 (one diff a.1.1 b.1.1 a.1.2.1 (eq.symm ▸ b.1.2.1))
  · intro x z t ht h hit
    obtain ⟨rfl,i,y,ji,xy,o⟩ := h
    rcases mem_insert.mp hit with e|d
    · exact listBefore_ne xy (one ji.ne (e ▸ o.1.2.1) xy.1 o.1.1 xy.2.1)
    obtain ⟨a,xz⟩ := (mem_filter.mp d).2
    exact descending_no_direct free one ji xy (strong ht o) xz
  · intro x z t u ht hu d e
    obtain ⟨ez,i,y,ji,xy,o⟩ := d
    obtain ⟨fz,a,w,ba,xw,q⟩ := e
    have sy := strong ht o
    have sw := strong hu q
    rw [ez] at sy
    rw [fz] at sw
    have h := descending_middle free one ji ba xy sy xw sw
    refine Prod.ext ?_ (ez.trans fz.symm)
    by_contra diff
    exact listBefore_ne sy.1 (one diff sy.1.1 (h.symm ▸ sw.1.1) sy.1.2.1 sw.1.2.1)

/-- In the absence of a flat witness, fewer than M/r positions suffice
to enforce both packing conditions. Routes are always tested on src. -/
theorem packed_remainder (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (fail : ¬ Flat n p 6 M (Crest.fee (roleCost 4 r))) :
    ∃ A ⊆ pieceIncidences src univ, Packed src (M/p) A ∧
      r * (pieceIncidences src univ \ A).card < M := by
  obtain ⟨kept,part,good,low⟩ := (turn_realized ss src (M/p) false).drop _ ss free one hp long
    cap (fun _ => List.Sublist.refl _) (by decide : 0 < 4) fail
  let A := pieceIncidences kept univ
  have sub : A ⊆ pieceIncidences src univ := by
    intro t on
    obtain ⟨m,h⟩ := mem_pieceIncidences.mp on
    exact mem_pieceIncidences.mpr ⟨m,(part _).subset h⟩
  refine ⟨A,sub,packed_of_turn ss free one A
    (fun t on => good _ _ (mem_pieceIncidences.mp on).2),?_⟩
  have ac : A.card = mass kept := pieceIncidences_card (fun i => (part i).nodup (ss i)) univ
  have sc : (pieceIncidences src univ).card = mass src := pieceIncidences_card ss univ
  have eq := card_sdiff_add_card_eq_card sub
  rw [ac,sc] at eq
  rw [← eq,mul_add] at low
  omega

end OnlineReachabilityPreservers.Shore
