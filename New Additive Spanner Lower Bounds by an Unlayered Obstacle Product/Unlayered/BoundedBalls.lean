import Unlayered.Clusters
import Unlayered.LongCycles
namespace Unlayered.Stretch
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V} {k d : ℕ}

def around (G : SimpleGraph V) (x : V) := univ.filter fun y => G.Adj x y
def degreeAt (G : SimpleGraph V) (x : V) := (around G x).card
def Bounded (G : SimpleGraph V) (d : ℕ) := ∀ x, degreeAt G x ≤ d

theorem mem_around : y ∈ around G x ↔ G.Adj x y := by simp [around]

theorem sum_bound (G : SimpleGraph V) : ∑ x : V, degreeAt G x ≤ 2*(edges G).card := by
  have h (x : V) : degreeAt G x ≤ ((edges G).filter fun e => x ∈ e).card := by
    apply card_le_card_of_injOn (fun y => s(x,y))
    · intro y hy
      exact mem_filter.mpr ⟨(in_edges _ _).mpr (mem_around.mp hy),Sym2.mem_mk_left ..⟩
    · intro y _ z _ h
      rcases Sym2.eq_iff.mp h with ⟨_,h⟩|⟨h₁,h₂⟩
      · exact h
      · exact h₂.trans h₁
  have h' (e : Sym2 V) : (univ.filter fun x : V => x ∈ e).card ≤ 2 := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hs : (univ.filter fun x : V => x ∈ s(a,b)) ⊆ {a,b} := by
        intro x hx;simpa [Sym2.mem_iff] using (mem_filter.mp hx).2
      exact (card_le_card hs).trans ((card_insert_le ..).trans (by simp))
  refine (sum_le_sum (fun x _ => h x)).trans ?_
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  exact (sum_le_sum (fun e _ => h' e)).trans_eq (by simp [mul_comm])

theorem bounded_insert (h : Bounded G d) (hx : degreeAt G x < d) (hy : degreeAt G y < d) :
    Bounded (G ⊔ edge x y) d := by
  intro z
  have hf (w : V) (hw : w ∈ around (G ⊔ edge x y) z) :
      w ∈ around G z ∨ (z = x ∧ w = y) ∨ (z = y ∧ w = x) := by
    have he : s(z,w) ∈ (G ⊔ edge x y).edgeSet := mem_around.mp hw
    rw [edgeSet_sup,edgeSet_edge] at he
    exact he.elim (fun h => .inl (mem_around.mpr h)) (fun h => .inr (Sym2.eq_iff.mp h.1))
  by_cases h₁ : z = x
  · subst z
    have hs : around (G ⊔ edge x y) x ⊆ insert y (around G x) := by
      intro w hw; rw [mem_insert];rcases hf w hw with h|⟨_,h⟩|⟨a,b⟩
      · exact .inr h
      · exact .inl h
      · exact .inl (b.trans a)
    exact (card_le_card hs).trans ((card_insert_le ..).trans hx)
  by_cases h₂ : z = y
  · subst z
    have hs : around (G ⊔ edge x y) y ⊆ insert x (around G y) := by
      intro w hw; rw [mem_insert];rcases hf w hw with h|⟨a,_⟩|⟨_,h⟩
      · exact .inr h
      · exact (h₁ a).elim
      · exact .inl h
    exact (card_le_card hs).trans ((card_insert_le ..).trans hy)
  exact (card_le_card (show around (G ⊔ edge x y) z ⊆ around G z from
    fun w hw => (hf w hw).resolve_right (by tauto))).trans (h z)

theorem ball_size (h : Bounded G d) (x : V) (k : ℕ) :
    (ball G univ x k).card ≤ (d+1)^k := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    let S := ball G univ x k
    have hs : ball G univ x (k+1) ⊆ S.biUnion (fun u => insert u (around G u)) := by
      intro v hv
      rcases (mem_filter.mp hv).2 with hv|⟨u,hu,he⟩
      · exact mem_biUnion.mpr ⟨v,hv,mem_insert_self ..⟩
      · exact mem_biUnion.mpr ⟨u,hu,mem_insert_of_mem (mem_around.mpr he)⟩
    have hh (u : V) : (insert u (around G u)).card ≤ d+1 :=
      (card_insert_le ..).trans (Nat.add_le_add_right (h u) _)
    refine (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum (fun u _ => hh u)).trans ?_))
    rw [sum_const,smul_eq_mul,pow_succ]
    exact Nat.mul_le_mul_right _ ih

theorem walk_mem (p : G.Walk x y) (h : p.length ≤ k) : x ∈ ball G univ y k := by
  induction p generalizing k with
  | nil => exact center (mem_univ _) _ _
  | @cons x z y e p ih =>
    rw [Walk.length_cons] at h
    cases k with
    | zero => omega
    | succ k =>
      exact mem_filter.mpr ⟨mem_univ _,.inr ⟨z,ih (by omega),e.symm⟩⟩
end
end Unlayered.Stretch
