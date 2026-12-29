import LocalError.LightWork
namespace LocalError.Lamp
open SimpleGraph Finset Ordered
variable {n : ℕ}

def run (L : Table n) (x : Fin n) (four : Bool) (ε : ℚ) :=
  if clean L && decide (0 < ε) then
    some (Lamp.compute (graph L) (List.finRange n) (weight L) x four ε)
  else none

theorem invalid (L : Table n) (x : Fin n) (four : Bool) (ε : ℚ)
    (h : clean L = false ∨ ε ≤ 0) : Lamp.run L x four ε = none := by
  rcases h with h|h
  · simp [Lamp.run,h]
  simp [Lamp.run,not_lt.mpr h]

/-- A root witnesses nonemptiness. Connectivity is an input promise, as in the lightness results. -/
theorem run_spec (L : Table n) (x : Fin n) (four : Bool) (ε : ℚ)
    (h : clean L = true) (he : 0 < ε) (conn : ∀ u v, Nonempty ((graph L).Walk u v)) :
    ∃ o, Lamp.run L x four ε = some o ∧ (∀ r ∈ L, weight L r.1 = r.2) ∧
      Prim.Minimum (model L h) o.tree ∧ Bound (model L h) four ε o.edges ∧
      Work (graph L) (List.finRange n) (weight L) n L.length o := by
  let _ : DecidableRel (model L h).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  obtain ⟨ht,hb⟩ := output (N := model L h) (w := weight L) (ε := ε)
    List.mem_finRange (List.nodup_finRange n) (fun _ => rfl) conn x four (by exact_mod_cast he)
  have hw := work_spec (N := model L h) (w := weight L)
    List.mem_finRange (List.nodup_finRange n) (fun _ => rfl) conn x four ε L.length
  rw [Fintype.card_fin] at hw
  rw [Lamp.run,ite_eq_left (by simp [h,he])]
  exact ⟨_,rfl,entry L h,ht,hb,hw⟩
end LocalError.Lamp
