import BodwinFlics.Embedding
/-! §2.3. Within each cluster the straight SC arc exists, is simple,
uses only the designated cluster and realizes the gap. -/
namespace BodwinFlics
open SimpleGraph
variable {n N B : ℕ} (h : 4*B*n ≤ N) (u : Fin n)

theorem increasing_arc (i j : Fin B) (hij : i ≤ j) :
    ∃ p : (cycleGraph N).Walk (slot h u i) (slot h u j),
      p.IsPath ∧ p.length = j.val-i.val ∧
      ∀ x ∈ p.support, ∃ l : Fin B, i ≤ l ∧ x = slot h u l := by
  generalize hc : j.val-i.val = m
  induction m generalizing i with
  | zero =>
    have heq : i = j := by omega
    subst i
    refine ⟨.nil, by simp, rfl,?_⟩
    intro x hx
    exact ⟨j, le_rfl,by simpa using hx⟩
  | succ m ih =>
    let z : Fin B := ⟨i.val+1,by omega⟩
    have hz : z.val = i.val+1 := rfl
    have hlt : slot h u i < slot h u z := by
      change 4*B*u.val+i.val < 4*B*u.val+z.val
      omega
    have hadj : (cycleGraph N).Adj (slot h u i) (slot h u z) := by
      apply cycleGraph_adj'.mpr
      right
      rw [Fin.sub_val_of_le hlt.le]
      simp [slot,hz]
      omega
    obtain ⟨p,hp,hL,hv⟩ := ih z (by omega) (by omega)
    refine ⟨.cons hadj p, ?_,by rw [Walk.length_cons,hL],?_⟩
    · apply (Walk.cons_isPath_iff _ _).mpr
      refine ⟨hp,fun hm => ?_⟩
      obtain ⟨l,hl,he⟩ := hv _ hm
      have := (slot_eq h he).2
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hh
      · exact ⟨i,le_rfl,rfl⟩
      obtain ⟨l,hl,he⟩ := hv x hh
      exact ⟨l,by omega,he⟩

theorem direct_arc (i j : Fin B) :
    ∃ p : (cycleGraph N).Walk (slot h u i) (slot h u j),
      p.IsPath ∧ p.length = gap (i,j) ∧
      ∀ x ∈ p.support, ∃ l : Fin B, x = slot h u l := by
  rcases le_total i j with hij|hji
  · obtain ⟨p,hp,hL,hv⟩ := increasing_arc h u i j hij
    refine ⟨p,hp,?_,fun x hx => ?_⟩
    · change p.length = i.val-j.val + (j.val-i.val)
      omega
    · obtain ⟨l,_,he⟩ := hv x hx
      exact ⟨l,he⟩
  · obtain ⟨p,hp,hL,hv⟩ := increasing_arc h u j i hji
    refine ⟨p.reverse,hp.reverse,?_,fun x hx => ?_⟩
    · rw [Walk.length_reverse,hL]
      change i.val-j.val = i.val-j.val + (j.val-i.val)
      omega
    · rw [Walk.support_reverse,List.mem_reverse] at hx
      obtain ⟨l,_,he⟩ := hv x hx
      exact ⟨l,he⟩

theorem direct_shortest (i j : Fin B)
    (p : (cycleGraph N).Walk (slot h u i) (slot h u j)) : gap (i,j) ≤ p.length := by
  by_cases hl : p.length ≤ 3*B
  · exact (short_arc h p hl).2
  change i.val-j.val + (j.val-i.val) ≤ p.length
  omega

end BodwinFlics
