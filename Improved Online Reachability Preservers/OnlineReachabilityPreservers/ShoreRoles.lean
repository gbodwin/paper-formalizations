import OnlineReachabilityPreservers.ShoreHubFlat

/-! A role may be played by any one incidence of a surviving tight pair.
The role can specify both forbidden path labels and forbidden vertices.
Each exclusion is allowed to depend on the marked incidence. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h M r : ℕ} {src rows : Family n p}

abbrev Role (n p : ℕ) := Fin p → Fin n → Finset (Fin p) → Finset (Fin n) → Prop

def CanPlay (P : Role n p) (h : ℕ) (j : Fin p) (z : Fin n) :=
  ∀ F G, F.card ≤ h → G.card ≤ h → P j z F G

def Realized (src rows : Family n p) (W : ℕ) (P : Role n p) :=
  ∀ out : Family n p, (∀ i, (out i).Sublist (rows i)) →
    ∀ i x y, Tight src out W i x y → ∃ j z, z ∈ out j ∧
      ∀ F G, (∀ k v, v ∈ out k → k ≠ j → k ∉ F) →
        (∀ k v, v ∈ out k → v ≠ z → v ∉ G) → P j z F G

variable {P : Role n p}

theorem Realized.cut (play : Realized src rows W P)
    (ss : ∀ i, (rows i).Nodup) (ph : 0 < h)
    (miss : ∀ i, ∀ x ∈ rows i, ¬ CanPlay P h i x) :
    ∃ out : Family n p, (∀ i, (out i).Sublist (rows i)) ∧
      mass rows ≤ (4*h)*(4*h)*mass out ∧ ∀ i x y, ¬ Tight src out W i x y := by
  classical
  have choosePair (i : Fin p) (x : Fin n) :
      ∃ F G, F.card ≤ h ∧ G.card ≤ h ∧ (x ∈ rows i → ¬ P i x F G) := by
    by_cases on : x ∈ rows i
    · have no := miss i x on
      unfold CanPlay at no
      push Not at no
      obtain ⟨F,G,s,t,bad⟩ := no
      exact ⟨F,G,s,t,fun _ => bad⟩
    exact ⟨∅,∅,by simp,by simp,fun e => (on e).elim⟩
  choose F G fs gs fail using choosePair
  obtain ⟨mid,part,keep,off⟩ := cut_incidence Prod.fst ss ph
    (fun a => (F a.1 a.2).erase a.1) (fun _ => notMem_erase _ _)
    (fun _ => (card_le_card (erase_subset ..)).trans (fs _ _))
  obtain ⟨out,sub,low,away⟩ := cut_incidence Prod.snd (fun i => (part i).nodup (ss i)) ph
    (fun a => (G a.1 a.2).erase a.2) (fun _ => notMem_erase _ _)
    (fun _ => (card_le_card (erase_subset ..)).trans (gs _ _))
  have incl i := (sub i).trans (part i)
  refine ⟨out,incl,?_,?_⟩
  · rw [mul_assoc]
    exact keep.trans (Nat.mul_le_mul_left _ low)
  intro i x y e
  obtain ⟨j,z,hz,act⟩ := play out incl i x y e
  apply fail j z ((incl j).subset hz)
  apply act
  · exact fun k v hv ne on => off j z ((sub j).subset hz) k v ((sub k).subset hv)
      (mem_erase.mpr ⟨ne,on⟩)
  exact fun k v hv ne on => away j z hz k v hv (mem_erase.mpr ⟨ne,on⟩)

theorem Realized.restrict (play : Realized src rows W P) {out : Family n p}
    (part : ∀ i, (out i).Sublist (rows i)) : Realized src out W P :=
  fun kept sub => play kept (fun i => (sub i).trans (part i))

def roleCost (h r : ℕ) := hubCost 1 1 (r*((4*h)*(4*h)))

theorem Realized.flat (play : Realized src rows (M/p) P)
    (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (part : ∀ i, (rows i).Sublist (src i)) (ph : 0 < h)
    (share : M ≤ r*mass rows) (miss : ∀ i, ∀ x ∈ rows i, ¬ CanPlay P h i x) :
    Flat n p 6 M (Crest.fee (roleCost h r)) := by
  classical
  obtain ⟨out,sub,keep,fail⟩ := play.cut (fun i => (part i).nodup (ss i)) ph miss
  have incl i := (sub i).trans (part i)
  have all : exceptions src out (M/p) 1 1 = mass out := by
    refine sum_congr rfl fun i _ => ?_
    have bad (x : Fin n) (_ : x ∈ (out i).toFinset) : ¬ Hub src out (M/p) 1 1 i x := by
      intro hub
      obtain ⟨y,e,_⟩ := hub.1
      exact fail i x y e.1
    rw [filter_eq_self.mpr bad,List.toFinset_card_of_nodup ((incl i).nodup (ss i))]
  exact exceptions_flat ss free one hp long cap incl (BinLabels.all _ _ _ (by decide : 0 < 1))
    (by decide) (by decide : 0 < 1) (r:=r*((4*h)*(4*h)))
    (by rw [all,mul_assoc];exact share.trans (Nat.mul_le_mul_left _ keep))

end OnlineReachabilityPreservers.Shore
