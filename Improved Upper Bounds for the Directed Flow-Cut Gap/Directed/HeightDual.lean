import Directed.HeightLift
namespace Directed.Height
open Finset LP
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {A : I → J → ℚ} {b : I → ℚ} {d : J → ℚ}
    {x : J → ℚ} {y : I → ℚ} {k n : ℕ}

structure DataBound (A : I → J → ℚ) (b : I → ℚ) (d : J → ℚ) (k : ℕ) : Prop where
  coeff : ∀ i j, Small k (A i j)
  rhs : ∀ i, Small k (b i)
  cost : ∀ j, Small k (d j)

def left (A : I → J → ℚ) (b : I → ℚ) (i : I) : Row (I ⊕ J) :=
  (Sum.elim (fun _ => 0) (A i), b i)
def right (A : I → J → ℚ) (d : J → ℚ) (j : J) : Row (I ⊕ J) :=
  (Sum.elim (fun i => -A i j) (fun _ => 0), -d j)
def gap (b : I → ℚ) (d : J → ℚ) : Row (I ⊕ J) :=
  (Sum.elim b (fun j => -d j),0)
noncomputable def systemRows (A : I → J → ℚ) (b : I → ℚ) (d : J → ℚ) :=
  insert (gap b d) ((univ.image (left A b)) ∪ (univ.image (right A d)))

theorem system_bound (h : DataBound A b d k) : Bounded (systemRows A b d) k := by
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · refine ⟨?_,zero _⟩
    rintro (i|j)
    · exact h.rhs i
    · exact (h.cost j).neg
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    refine ⟨?_,h.rhs i⟩
    rintro (i'|j)
    · exact zero _
    · exact h.coeff i j
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  refine ⟨?_,(h.cost j).neg⟩
  rintro (i|j')
  · exact (h.coeff i j).neg
  · exact zero _

theorem system_fits (z : I ⊕ J → ℚ) :
    Fits univ (systemRows A b d) z ↔
    Primal A b (fun j => z (.inr j)) ∧ Dual A d (fun i => z (.inl i)) ∧
      ∑ j, d j * z (.inr j) = ∑ i, b i * z (.inl i) := by
  constructor
  · intro f
    have hp : Primal A b (fun j => z (.inr j)) := by
      refine ⟨fun _ => f.1 _,fun i => ?_⟩
      have h := f.2 (left A b i) (by simp [systemRows])
      simpa [Fintype.sum_sum_type,left] using h
    have hd : Dual A d (fun i => z (.inl i)) := by
      refine ⟨fun _ => f.1 _,fun j => ?_⟩
      have h := f.2 (right A d j) (by simp [systemRows])
      simpa [Fintype.sum_sum_type,right,sum_neg_distrib] using h
    refine ⟨hp,hd,le_antisymm (LP.weak hp hd) ?_⟩
    have h := f.2 (gap b d) (mem_insert_self ..)
    simpa [Fintype.sum_sum_type,gap,sum_neg_distrib,← sub_eq_add_neg] using h
  rintro ⟨hp,hd,e⟩
  constructor
  · rintro (i|j)
    · exact hd.1 _
    · exact hp.1 _
  intro p h
  rw [Fintype.sum_sum_type]
  rcases mem_insert.mp h with rfl | h
  · simp [gap,sum_neg_distrib,e]
  rcases mem_union.mp h with h | h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simpa [left] using hp.2 i
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  simpa [right,sum_neg_distrib] using hd.2 j

theorem bounded_duality (hx : Primal A b x) (hy : Dual A d y)
    (h : DataBound A b d k) (hn : Fintype.card I + Fintype.card J ≤ n) :
    ∃ u v, Primal A b u ∧ Dual A d v ∧ ∑ j, d j*u j = ∑ i, b i*v i ∧
      Rational.height u ≤ 2^allowance n k ∧ Rational.height v ≤ 2^allowance n k := by
  obtain ⟨f,g,hf,hg,e⟩ := LP.strong hx hy
  have fit := (system_fits (A:=A) (b:=b) (d:=d) (Sum.elim g f)).mpr ⟨hf,hg,e⟩
  have sz : (univ : Finset (I ⊕ J)).card ≤ n := by rw [card_univ,Fintype.card_sum]; exact hn
  obtain ⟨z,hz,s⟩ := bounded_feasible sz (system_bound h) fit
  obtain ⟨p,q,t⟩ := (system_fits z).mp hz
  exact ⟨_,_,p,q,t,Finset.sup_le (fun j _ => max_le (s (.inr j)).1 (s (.inr j)).2),
    Finset.sup_le (fun i _ => max_le (s (.inl i)).1 (s (.inl i)).2)⟩
end Directed.Height
