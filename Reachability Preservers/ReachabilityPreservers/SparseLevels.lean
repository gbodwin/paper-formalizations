import ReachabilityPreservers.Distance
namespace ReachabilityPreservers.MDGC
open Finset Density Search
variable {V : Type*} [LinearOrder V] [Fintype V] {G : Graph V} {s v : V} {D : ℕ}

theorem residue {q i : ℕ} (p : 0 < D) (m : i < D) (l : D ≤ q) :
    ∃ a ≤ q, q-a ≤ D ∧ a%D = i := by
  have e := Nat.mod_add_div q D
  have x := Nat.mod_lt q p
  by_cases r : i ≤ q%D
  · exact ⟨i+D*(q/D),by omega,by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt m]⟩
  have z : D*(q/D-1) = D*(q/D)-D := by rw [Nat.mul_sub,mul_one]
  exact ⟨i+D*(q/D-1),by omega,by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt m]⟩

omit [LinearOrder V] [Fintype V] in
theorem small_class (T : Finset V) (f : V → ℕ) (p : 0 < D) :
    ∃ i < D, (T.filter fun w => f w % D = i).card*D ≤ T.card := by
  let cnt := fun j => (T.filter fun w => f w % D = j).card
  obtain ⟨i,m,l⟩ := exists_min_image (range D) cnt (nonempty_range_iff.mpr p.ne')
  refine ⟨i,mem_range.mp m,?_⟩
  have k : ∑ _j ∈ range D, cnt i ≤ ∑ j ∈ range D, cnt j := sum_le_sum l
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm,← card_eq_sum_card_fiberwise
    (s := T) (t := range D) (f := fun w => f w % D) (fun _ _ => mem_range.mpr (Nat.mod_lt _ p))] at k
  exact k

def radius (G : Graph V) := min (Fintype.card V) (G.card+1)

theorem sparse (G : Graph V) (s : V) (p : 0 < D) (l : D ≤ radius G) :
    ∃ S : Finset V, S ⊆ fromNode G s ∧ S.card*D ≤ 2*(G.card+1) ∧
      (D = radius G → ∀ v ∈ S, v = s) ∧
      ∀ w, Reach G s w → ∃ v ∈ S, w ∈ layer G v D := by
  have m : D ≤ G.card+1 := l.trans (min_le_right _ _)
  by_cases z : D = radius G
  · refine ⟨{s},singleton_subset_iff.mpr ((from_spec _ _ _).mpr .refl),
      by rw [card_singleton,one_mul]; omega,fun _ _ a => mem_singleton.mp a,fun w y =>
      ⟨s,mem_singleton_self _,z.symm ▸ close y⟩⟩
  obtain ⟨i,k,b⟩ := small_class (fromNode G s) (rank G s) p
  let T := (fromNode G s).filter fun w => rank G s w % D = i
  refine ⟨insert s T,insert_subset ((from_spec _ _ _).mpr .refl) (filter_subset _ _),?_,
    fun h => (z h).elim,?_⟩
  · apply le_trans (Nat.mul_le_mul_right D (card_insert_le s T))
    rw [Nat.succ_mul]
    have y : T.card*D ≤ G.card+1 := b.trans (reach_size _ _)
    omega
  intro w a
  have r := earliest a
  by_cases u : rank G s w ≤ D
  · exact ⟨s,mem_insert_self _ _,Rounding.later u r.1⟩
  obtain ⟨q,j,t,e⟩ := residue p k (le_of_not_ge u)
  obtain ⟨v,h,y⟩ := ancestor r j
  have g := sound h.1
  have f := earliest g
  have eq := le_antisymm (f.2 _ h.1) (h.2 _ f.1)
  exact ⟨v,mem_insert_of_mem (mem_filter.mpr ⟨(from_spec _ _ _).mpr g,by rw [eq,e]⟩),
    Rounding.later t y⟩
end ReachabilityPreservers.MDGC
