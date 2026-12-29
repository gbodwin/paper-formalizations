import MLWAS.Access
namespace MLWAS
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C U S : Finset V} {d t : ℕ}


variable {ι : Type} (I : Finset ι) (D : ι → Trip G)

def bill (H : Edges V) (M : Family V) := ∑ i ∈ I, price H M (D i)
def cap (G : Graph V) (A : Family V) (p : ℕ) := p * (4 * (2*G.W+1)) * A.card

theorem total_drop (p : Ready G A H) (M : Family V) :
    bill I D H M ^ 2 ≤ I.card * (4 * (2*G.W+1)) *
      ∑ C ∈ A, (bill I D H M - bill I D H (insert C M)) := by
  have cs := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℕ)) (fun i => price H M (D i))
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  have h := sum_le_sum (s := I) fun i _ => price_sq p M (D i)
  rw [← mul_sum,sum_comm] at h
  refine cs.trans ((Nat.mul_le_mul_left _ h).trans ?_)
  rw [← mul_assoc]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro C _
  rw [sum_tsub_distrib _ (fun i _ => price_insert H M (D i) C)]
  exact le_rfl

theorem progress (p : Ready G A H) (M : Family V) :
    ∃ N : Family V, N ⊆ A ∪ M ∧ N.card ≤ M.card + 1 ∧
      bill I D H N ≤ bill I D H M ∧
      bill I D H M ^ 2 ≤ cap G A I.card * (bill I D H M - bill I D H N) := by
  have d := total_drop I D p M
  rcases A.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty,mul_zero] at d
    exact ⟨M,subset_union_right,by omega,le_rfl,d.trans (Nat.zero_le _)⟩
  let f := fun C => bill I D H M - bill I D H (insert C M)
  obtain ⟨C,hc,best⟩ := exists_max_image A f ne
  refine ⟨insert C M,insert_subset (mem_union_left _ hc) subset_union_right,
    card_insert_le ..,sum_le_sum (fun i _ => price_insert H M (D i) C),d.trans ?_⟩
  unfold cap
  rw [mul_assoc (I.card * _) A.card]
  simpa only [smul_eq_mul] using Nat.mul_le_mul_left (I.card * (4 * (2*G.W+1)))
    (sum_le_card_nsmul A f _ best)

theorem recurrence {X Y k B : ℕ} (h : k*X ≤ B) (le : Y ≤ X)
    (gain : X^2 ≤ B*(X-Y)) : (k+1)*Y ≤ B := by
  by_cases h0 : X = 0
  · have : Y = 0 := by omega
    simp [this]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h0)
  calc
    _ = k*X*Y + X*Y := by ring
    _ ≤ B*Y + B*(X-Y) := Nat.add_le_add (Nat.mul_le_mul_right _ h)
      ((Nat.mul_le_mul_left X le).trans (by rwa [← sq]))
    _ = _ := by rw [← Nat.mul_add,Nat.add_sub_of_le le]

/-- Repeatedly mark a cluster of maximum aggregate saving. -/
theorem select (p : Ready G A H) (k : ℕ) :
    ∃ M ⊆ A, M.card ≤ k ∧ k * bill I D H M ≤ cap G A I.card := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ k ih =>
    obtain ⟨M,hM,small,h⟩ := ih
    obtain ⟨N,hN,c,le,drop⟩ := progress I D p M
    exact ⟨N,hN.trans (union_subset Subset.rfl hM),by omega,recurrence h le drop⟩

def additions (H : Edges V) (M : Family V) := I.biUnion fun i => (getCut H M (D i)).add

theorem additions_spec (H : Edges V) (M : Family V) :
    additions I D H M ⊆ G.E ∧ (additions I D H M).card ≤ bill I D H M := by
  refine ⟨?_,card_biUnion_le.trans (sum_le_sum fun i _ => (getCut H M (D i)).small)⟩
  intro e he
  obtain ⟨i,_,h⟩ := mem_biUnion.mp he
  exact (getCut H M (D i)).sub h

theorem cut_pre {i : ι} (hi : i ∈ I) {M : Family V} (h : H ⊆ K)
    (m : additions I D H M ⊆ K) :
    Walk G K (D i).x (getCut H M (D i)).z (getCut H M (D i)).left := by
  apply (getCut H M (D i)).pre.mono
  exact union_subset h fun e he => m (mem_biUnion.mpr ⟨i,hi,he⟩)

def back (H : Edges V) (M : Family V) (h : H ⊆ G.E) (d : Trip G) : Trip G :=
  let c := getCut H M d
  { x := d.y
    y := c.z
    len := c.right
    path := c.rem.rev
    shortest := by
      intro k r
      have e := d.shortest _ ((c.pre.mono (union_subset h c.sub)).append r.rev)
      have := c.total
      omega }

end
end MLWAS
