import Directed.LiftOriginal
namespace Directed.Potential
open Finset Height Poly
variable {I J : Type} [Fintype I] [Fintype J]
    {A : I → J → ℚ} {c : I → ℚ} {d x : J → ℚ} {y : I → ℚ} {k : ℕ}

def Exact (A : I → J → ℚ) (c : I → ℚ) (d x : J → ℚ) (y : I → ℚ) :=
  LP.Primal A c x ∧ LP.Dual A d y ∧ dot d x = dot c y

instance decExact (A : I → J → ℚ) (c : I → ℚ) (d x : J → ℚ) (y : I → ℚ) :
    Decidable (Exact A c d x y) := by unfold Exact; infer_instance

theorem Exact.opt (p : Exact A c d x y) (u) (h : LP.Primal A c u) : dot d u ≤ dot d x :=
  (LP.weak h p.2.1).trans_eq p.2.2.symm

theorem exact_iff (q : LP.Dual A d y) :
    (∃ v, Exact A c d x v) ↔ LP.Primal A c x ∧ ∀ u, LP.Primal A c u → dot d u ≤ dot d x := by
  refine ⟨fun ⟨_,p⟩ => ⟨p.1,p.opt⟩,?_⟩
  rintro ⟨p,o⟩
  obtain ⟨u,v,f,g,e⟩ := LP.strong p q
  exact ⟨v,p,g,le_antisymm (LP.weak p g) (e.symm.le.trans (o u f))⟩

abbrev JointRow (I J : Type) := I ⊕ J ⊕ Unit
abbrev JointCol (I J : Type) := J ⊕ I

def joint (A : I → J → ℚ) (c : I → ℚ) (d : J → ℚ) : JointRow I J → JointCol I J → ℚ
  | .inl i => Sum.elim (A i) (fun _ => 0)
  | .inr (.inl j) => Sum.elim (fun _ => 0) (fun i => -A i j)
  | .inr (.inr _) => Sum.elim (fun j => -d j) c

def bounds (c : I → ℚ) (d : J → ℚ) : JointRow I J → ℚ
  | .inl i => c i
  | .inr (.inl j) => -d j
  | .inr (.inr _) => 0

def fst (t : JointCol I J → ℚ) (j : J) := t (.inl j)
def snd (t : JointCol I J → ℚ) (i : I) := t (.inr i)

theorem joint_iff (t : JointCol I J → ℚ) :
    LP.Primal (joint A c d) (bounds c d) t ↔ Exact A c d (fst t) (snd t) := by
  have row (i) : (∑ j, joint A c d (.inl i) j * t j) = ∑ j, A i j * fst t j := by
    rw [Fintype.sum_sum_type]
    simp [joint,fst]
  have col (j) : (∑ i, joint A c d (.inr (.inl j)) i * t i) = -∑ i, A i j * snd t i := by
    rw [Fintype.sum_sum_type]
    simp [joint,snd]
  have eq : (∑ i, joint A c d (.inr (.inr ())) i * t i) = -dot d (fst t) + dot c (snd t) := by
    rw [Fintype.sum_sum_type]
    simp [joint,fst,snd,dot]
  constructor
  · rintro ⟨n,f⟩
    have p : LP.Primal A c (fst t) :=
      ⟨fun j => n (.inl j),fun i => (row i).ge.trans (f (.inl i))⟩
    have q : LP.Dual A d (snd t) := by
      refine ⟨fun i => n (.inr i),fun j => ?_⟩
      exact neg_le_neg_iff.mp ((col j).ge.trans (f (.inr (.inl j))))
    have h : -dot d (fst t) + dot c (snd t) ≤ 0 := eq.ge.trans (f (.inr (.inr ())))
    exact ⟨p,q,le_antisymm (LP.weak p q) (by linarith)⟩
  rintro ⟨p,q,h⟩
  constructor
  · rintro (j|i)
    · exact p.1 j
    exact q.1 i
  rintro (i|j|⟨⟩)
  · exact (row i).le.trans (p.2 i)
  · exact (col j).le.trans (neg_le_neg (q.2 j))
  rw [eq,h,bounds]
  simp

omit [Fintype I] [Fintype J] in
theorem joint_bound (h : DataBound A c d k) :
    DataBound (joint A c d) (bounds c d) (fun _ => 0) k := by
  constructor
  · rintro (i|j|_) (u|v)
    · exact h.coeff i u
    · exact zero _
    · exact zero _
    · exact (h.coeff v j).neg
    · exact (h.cost u).neg
    exact h.rhs v
  · rintro (i|j|_)
    · exact h.rhs i
    · exact (h.cost j).neg
    exact zero _
  exact fun _ => zero _
end Directed.Potential
