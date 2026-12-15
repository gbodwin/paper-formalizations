import OnlineReachabilityPreservers.WillowCut

/-! Extract a fork-free view from all positions failing the uniform cut test. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

variable {h m M r : ℕ} {K : Type} [Fintype K] {key : Fin m → Cell n p → K}
  {S : Finset (Cell n p)}

noncomputable def step (src : Family n p) (W h : ℕ) (key : Fin m → Cell n p → K)
    (S : Finset (Cell n p)) := S.filter (Stable src W h key S)

def fee (r h m : ℕ) := charge (r * (4*(2*h))^m)

theorem select (nd : ∀ i, (src i).Nodup) (ph : 0 < h)
    (key : Fin m → Cell n p → K) (W : ℕ) (S : Finset (Cell n p)) :
    ∃ T ⊆ S, (S \ step src W h key S).card ≤ (4*(2*h))^m*T.card ∧
      ∀ v ∈ T, ¬ Fork src (view src T) W v.1 v.2 := by
  let A := S \ step src W h key S
  have masks (v : Cell n p) : ∃ D : Fin m → Finset K, (∀ l, (D l).card ≤ 2*h) ∧
      (v ∈ A → ¬ Fork src (view src (allow key S v D)) W v.1 v.2) := by
    by_cases on : v ∈ A
    · obtain ⟨a,b⟩ := mem_sdiff.mp on
      have bad : ¬ Stable src W h key S v := fun yes => b (mem_filter.mpr ⟨a,yes⟩)
      obtain ⟨D,hd,no⟩ := blocked nd bad
      exact ⟨D,hd,fun _ => no⟩
    exact ⟨fun _ => ∅,by simp,fun hit => (on hit).elim⟩
  choose D small deny using masks
  obtain ⟨T,part,low,good⟩ := pick_many A (by omega : 0 < 2*h) key D
    (fun v _ => small v) univ
  rw [card_univ,Fintype.card_fin] at low
  have sub : T ⊆ S := part.trans sdiff_subset
  refine ⟨T,sub,low,fun v hit f => deny v (part hit) (f.mono nd ?_)⟩
  exact fun u on => allowed.mpr ⟨sub on,fun l => good v hit u on l (mem_univ _)⟩

theorem one (s : Sound src) (ph : 0 < h) (hp : 0 < p) (long : p ≤ M)
    (cap : mass src ≤ M) (fail : ¬ RowBand.Flat n p 6 M (fee r h m))
    (key : Fin m → Cell n p → K) (sub : S ⊆ pieceIncidences src univ) :
    r*(S \ step src (M/p) h key S).card < M := by
  by_contra! high
  obtain ⟨T,part,pay,clear⟩ := select s.1 ph key (M/p) S
  exact fail (retained s (part.trans sub) hp long cap
    ((high.trans (Nat.mul_le_mul_left _ pay)).trans_eq (mul_assoc ..).symm) clear)

end OnlineReachabilityPreservers.Willow
