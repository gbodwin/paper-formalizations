import Spanning.DriftCap

namespace Spanning.Out.Drift
open Finset Classical
variable {n : ℕ} {G : Graph (Vertex n)} {x : Choice n} {q : Vertex n → ℕ}
  {v w : Vertex n}

def law (G : Graph (Vertex n)) (q : Vertex n → ℕ) :=
  Fintype.piFinset fun v => draw (nb G v) (q v)
def step (q : Vertex n → ℕ) (v : Vertex n) := Function.update q v (q v+1)
def take (x : Choice n) (v w : Vertex n) := Function.update x v (insert w (x v))
def drop (x : Choice n) (v w : Vertex n) := Function.update x v ((x v).erase w)
def fresh (G : Graph (Vertex n)) (x : Choice n) (v : Vertex n) := nb G v \ x v

theorem live (G : Graph (Vertex n)) (q : Vertex n → ℕ) : 0 < (law G q).card :=
  card_pos.mpr (Fintype.piFinset_nonempty.mpr fun _ => draw_live ..)

theorem row (a : x ∈ law G q) (v : Vertex n) :
    x v ⊆ nb G v ∧ (x v).card = min (q v) (nb G v).card :=
  mem_powersetCard.mp (Fintype.mem_piFinset.mp a v)

theorem avail (a : x ∈ law G q) (v : Vertex n) :
    (fresh G x v).card = (nb G v).card - q v := by
  rw [fresh,card_sdiff_of_subset (row a v).1,(row a v).2]
  omega

theorem added (a : x ∈ law G q) (h : w ∈ fresh G x v) :
    take x v w ∈ law G (step q v) ∧ w ∈ take x v w v := by
  obtain ⟨b,c⟩ := mem_sdiff.mp h
  have l : q v < (nb G v).card := by
    have f := card_pos.mpr (show (fresh G x v).Nonempty from ⟨_,h⟩)
    rw [avail a] at f
    omega
  refine ⟨Fintype.mem_piFinset.mpr fun i => ?_,by simp [take]⟩
  by_cases e : i = v
  · subst i
    simp only [take,step,Function.update_self,draw,mem_powersetCard,card_insert_of_notMem c]
    exact ⟨insert_subset b (row a v).1,by rw [(row a v).2];omega⟩
  · simp only [take,step,Function.update_of_ne e]
    exact Fintype.mem_piFinset.mp a i

theorem removed (l : q v < (nb G v).card) (a : x ∈ law G (step q v)) (h : w ∈ x v) :
    drop x v w ∈ law G q ∧ w ∈ fresh G (drop x v w) v := by
  refine ⟨Fintype.mem_piFinset.mpr fun i => ?_,mem_sdiff.mpr ⟨(row a v).1 h,by simp [drop]⟩⟩
  by_cases e : i = v
  · subst i
    simp only [drop,Function.update_self,draw,mem_powersetCard,card_erase_of_mem h]
    exact ⟨(erase_subset ..).trans (row a v).1,by
      rw [(row a v).2,step,Function.update_self];omega⟩
  · have b := Fintype.mem_piFinset.mp a i
    simpa only [drop,step,Function.update_of_ne e] using b

theorem transport (l : q v < (nb G v).card) (F : Choice n → ℕ) :
    (∑ x ∈ law G q, ∑ w ∈ fresh G x v, F (take x v w)) =
      (q v + 1)*∑ x ∈ law G (step q v), F x := by
  let E := fun x : Choice n => x v
  have h : (∑ x ∈ law G (step q v), ∑ _ ∈ E x, F x) =
      (q v + 1)*∑ x ∈ law G (step q v), F x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    unfold E
    rw [(row hx v).2,step,Function.update_self,min_eq_left l]
  rw [← h,sum_sigma' _ (fun x => fresh G x v) (fun x w => F (take x v w)),
    sum_sigma' _ E (fun x _ => F x)]
  refine sum_bij' (fun z _ => ⟨take z.1 v z.2,z.2⟩) (fun z _ => ⟨drop z.1 v z.2,z.2⟩)
    (fun z hz => mem_sigma.mpr (added (mem_sigma.mp hz).1 (mem_sigma.mp hz).2))
    (fun z hz => mem_sigma.mpr (removed l (mem_sigma.mp hz).1 (mem_sigma.mp hz).2))
    ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,w⟩ hx
    have b : w ∉ x v := (mem_sdiff.mp (mem_sigma.mp hx).2).2
    simp [take,drop,erase_insert b]
  · rintro ⟨x,w⟩ hx
    have b : w ∈ x v := (mem_sigma.mp hx).2
    simp [take,drop,insert_erase b]

end Spanning.Out.Drift
