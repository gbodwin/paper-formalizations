import OnlineReachabilityPreservers.ZoneJuniperChains

/-! Apply the two-copy matching bound to actual three-step returns.
Each selected edge has a distinct launch and landing, even across roles. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Juniper
open Finset Delta River MixedBlock
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows thin : Fin p → List (Fin n)} {S : Finset (Fin p)}

noncomputable def returns (rows : Fin p → List (Fin n)) (W : ℕ) (S : Finset (Fin p)) :
    Edges n p := univ.filter fun e =>
  e.1.1 = e.2.1 ∧ ∃ u v, Turn rows W (fun j => (rows j).toFinset) e.1.1 u e.1.2 e.2.2 v ∧
    ¬ Shield rows S e.1.1 u v

theorem resolves : Resolves rows W S (returns rows W S) := by
  intro i u x y v t no
  exact ⟨x,by simp,y,by simp,mem_filter.mpr ⟨mem_univ _,rfl,u,v,t,no⟩⟩

theorem extract (ss : ∀ i, (rows i).Nodup) (W : ℕ) (S : Finset (Fin p)) :
    ∃ F ⊆ returns rows W S, Apart F ∧
      ∃ U : Fin p → Finset (Fin n), (∀ i, U i ⊆ (rows i).toFinset) ∧ Ready rows W S U ∧
        (∑ i, (rows i).length) ≤ 2*F.card + ∑ i, (U i).card := by
  obtain ⟨D,m,U,part,ready,credit⟩ := cut ss (resolves (W:=W) (S:=S))
  let rank (z : Pos n p) := (rows z.1).idxOf z.2 / W
  have down : ∀ e ∈ returns rows W S, rank e.2 < rank e.1 := by
    rintro ⟨⟨i,x⟩,⟨j,y⟩⟩ h
    obtain ⟨eq,u,v,t,_⟩ := (mem_filter.mp h).2
    change i = j at eq
    subst j
    exact t.gap
  obtain ⟨F,sub,ok,pay⟩ := halve rank down m
  exact ⟨F,sub.trans m.1,ok,U,part,ready,by omega⟩

theorem obstruction (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (fail : ¬ Result n p (∑ i, (rows i).length))
    (part : ∀ i, (thin i).Sublist (rows i))
    (frame : Frame thin (4*(∑ i, (rows i).length)/p) S) :
    let M := ∑ i, (rows i).length
    ∃ F ⊆ returns thin (4*M/p) S, Apart F ∧
      50*(∑ i, (thin i).length) < 33*M + 100*F.card := by
  intro M
  obtain ⟨F,sub,ok,U,inside,ready,credit⟩ :=
    extract (fun i => (part i).nodup (ss i)) (4*M/p) S
  have few : 50*(∑ i, (U i).card) < 33*M := lt_of_not_ge fun many =>
    fail (Delta.indexed ss free hn hp dense long part frame inside ready many)
  exact ⟨F,sub,ok,by omega⟩

end OnlineReachabilityPreservers.Juniper
