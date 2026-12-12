import OnlineReachabilityPreservers.TwinHalfCount

/-! Restrict the count to returns on earlier rows. For a fixed
starting vertex the second row then determines the middle vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Crown
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {p h D L : ℕ} {V : Type*} [LinearOrder V] {rows : Fin p → List V}
  {i j a : Fin p} {x y w : V} {l : List (Fin p)}

theorem ordered (free : HalfBridgeFree (Before rows) (h+4))
    (ij : i < j) (aj : a < j) (xw : Before rows a x w)
    (ret : Route rows y x l) (nd : l.Nodup) (len : l.length ≤ h)
    (early : ∀ r ∈ l, r < i)
    (safe : ∀ v, Before rows j y v → ∀ r ∈ l, v ∉ rows r)
    (step : Before rows j y w) : False := by
  have guarded : Guarded rows (fun r _ => r < j) y x l := by
    clear step safe nd len xw
    induction ret with
    | nil => exact .nil _
    | @cons r u v z rest edge path ih =>
      exact .cons ⟨edge,(early _ (by simp)).trans ij⟩ (ih (fun s m => early s (by simp [m])))
  have fresh : a ∉ l := fun m => safe w step a m xw.2.1
  have off : j ∉ l := fun m => (early _ m).not_ge ij.le
  have ok : (l ++ [a]).Nodup :=
    List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨fresh,nd⟩)
  have terminal : Guarded rows (fun r _ => r < j) x w [a] := .cons ⟨xw,aj⟩ (.nil _)
  obtain ⟨d,small,b,river,_,_,all⟩ := (guarded.append terminal).exact_bridge ok
    (by simp [off,aj.ne.symm]) step (k := h+4) (by simp; omega)
  exact free small b (by rw [river]; exact all _)

theorem choices (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (big : D+h+h+1 ≤ (Arc.later rows (L+h) i y).card)
    (l : List (Fin p)) (short : l.length ≤ h) (early : ∀ r ∈ l, r < i)
    (S : Finset V) (low : S.card ≤ h) :
    ∃ k : Fin D ↪ Fin p, ∀ d, k d ∉ l.toFinset ∧ i < k d ∧ Arc.Clear rows i (k d) y ∧
      (∀ v, Before rows (k d) y v → v ∉ S) ∧
      (∀ v, Before rows (k d) y v → ∀ r ∈ l, v ∉ rows r) ∧
      ∃ u : Fin L ↪ V, ∀ q, u q ∉ S ∧ Before rows (k d) y (u q) := by
  classical
  have pay : l.toFinset.card ≤ h := (List.toFinset_card_le _).trans short
  choose E size clean using fun r => Arc.exception free r y
  let B := l.toFinset.biUnion E
  have cost : B.card ≤ h := (card_biUnion_le_card_mul _ E 1 fun r _ => size r).trans (by simpa using pay)
  obtain ⟨g,good⟩ := Twin.choices ss free big B cost S low
  refine ⟨g,fun t => ?_⟩
  obtain ⟨miss,lt,clear,away,u⟩ := good t
  refine ⟨fun m => (early _ (List.mem_toFinset.mp m)).not_ge lt.le,lt,clear,away,?_,u⟩
  intro v step r m
  exact clean r _ ((early _ m).trans lt)
    (fun hit => miss (mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr m,hit⟩)) step

end OnlineReachabilityPreservers.Detour.Crown
