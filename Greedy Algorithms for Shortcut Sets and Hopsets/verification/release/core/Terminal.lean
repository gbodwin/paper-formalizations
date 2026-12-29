import Execution
namespace ShortcutRAM
theorem transport (c : Config) (a b out : Mem) (un : ∀ j, rd a 13 j = rd b 13 j)
    (ht : Encodes c a out) : Encodes c b out := by
  have cnt (i : Nat) : tally c a i = tally c b i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hh : rd a 13 i = rd b 13 i := un i
      rw [tally,tally,ih,hh]
  have bit (i : Nat) : selected c b i ↔ selected c a i := by
    have hh : rd a 13 i = rd b 13 i := un i
    unfold selected; rw [hh]
  refine ⟨fun j => (ht.same j).trans (un j),ht.count.trans (cnt _),?_,?_⟩
  · intro u hu v hv h
    rw [← cnt]
    exact ht.forward u hu v hv ((bit _).mp h)
  intro j hj
  obtain ⟨u,hu,v,hv,he,hh,hpair⟩ := ht.backward j hj
  exact ⟨u,hu,v,hv,(bit _).mpr he,(cnt _).symm.trans hh,hpair⟩

/-- Once a pass observes a maximum below or at the cutoff, the final
output is exactly that pass's input bitset in increasing label order. -/
theorem output_from_stop (c : Config) (room : Room c) (k : Nat) (hk : k < passes c)
    (hr : ready c k) (hb : Bounded c (snapshot c k)) (halt : ¬live c (snapshot c k)) :
    Encodes c (states c k).1 (run c.n c.input).1 := by
  have un := ((one_round room k hr ⟨hb,fun hl => (halt hl).elim⟩).2 halt _ hk)
  exact transport c _ _ _ un ((final_output room).symm ▸ serialize_correct room _)
end ShortcutRAM
