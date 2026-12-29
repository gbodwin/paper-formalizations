import Better.Tie
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H J : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y : V} {n : ℕ} {P : Ledger V}

noncomputable def heads (H : SimpleGraph V) (w : Walk (arcs G) x y n) : Finset V := by
  classical exact (missing H w).image (fun i => w.atV (i+1))

theorem head_mem {w : Walk (arcs G) x y n} {v : V} :
    v ∈ heads H w ↔ ∃ i ∈ missing H w, w.atV (i+1) = v := by
  classical simp [heads]

theorem heads_sub (w : Walk (arcs G) x y n) : heads H w ⊆ vertices w := by
  intro v hv
  obtain ⟨i,h,rfl⟩ := head_mem.mp hv
  exact mem_vertices w _ (mem_missing.mp h).1

theorem heads_mono (w : Walk (arcs G) x y n) (inc : H ≤ J) : heads J w ⊆ heads H w := by
  intro v hv
  obtain ⟨i,h,rfl⟩ := head_mem.mp hv
  obtain ⟨lt,miss⟩ := mem_missing.mp h
  exact head_mem.mpr ⟨i,mem_missing.mpr ⟨lt,fun e => miss (inc e)⟩,rfl⟩

theorem head_count (d : G.edist x y = n) (w : Walk (arcs G) x y n) :
    (heads J w).card = (missing J w).card := by
  classical
  apply card_image_of_injOn
  intro i hi j hj e
  have sh : Short (arcs G) x y n := by
    intro m z
    have r := walk_bound (H := G) (fun _ _ a => mem_arcs.mp a) z
    rw [d] at r
    exact ENat.natCast_le_natCast.mp r
  exact Nat.succ.inj (w.inj (Subset.refl _) sh (mem_missing.mp hi).1 (mem_missing.mp hj).1 e)

theorem head_unique [DecidableEq V] (le : J ≤ G) (d : G.edist x y = n)
    (w : Walk (arcs G) x y n) (opt : ∀ v : Walk (arcs G) x y n,
      (missing J w).card ≤ (missing J v).card)
    (S : Finset V) (cl : ExactClass G J S) : (heads J w ∩ S).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨l,p⟩ := mem_inter.mp hu
  obtain ⟨r,q⟩ := mem_inter.mp hv
  obtain ⟨i,h,rfl⟩ := head_mem.mp l
  obtain ⟨j,k,rfl⟩ := head_mem.mp r
  have a := new_edges le d w opt S cl h k p q
  have b := new_edges le d w opt S cl k h q p
  rw [show i = j by omega]

namespace Contact
open scoped Classical
noncomputable def load (v : V) : List (Finset V) → ℕ
  | [] => 0
  | S :: L => (if v ∈ S then 1 else 0) + load v L

noncomputable def hits (A : Finset V) : List (Finset V) → ℕ
  | [] => 0
  | S :: L => (if (A ∩ S).Nonempty then 1 else 0) + hits A L

noncomputable def total : List (Finset V) → ℕ
  | [] => 0
  | S :: L => hits S L + total L

noncomputable def reserve (E : ℕ) (L : List (Finset V)) :=
  ∑ v : V, min E (load v L)

omit [Fintype V] in
theorem hit_bound (U A : Finset V) (sub : U ⊆ A) (L : List (Finset V))
    (one : ∀ S ∈ L, (U ∩ S).card ≤ 1) :
    ∑ v ∈ U, load v L ≤ hits A L := by
  induction L with
  | nil => simp [load,hits]
  | cons S L ih =>
    simp only [load,hits,sum_add_distrib]
    apply Nat.add_le_add _ (ih fun T h => one T (List.mem_cons_of_mem S h))
    rw [← sum_filter]
    have eq : U.filter (fun v => v ∈ S) = U ∩ S := by ext; simp
    rw [eq,sum_const,smul_eq_mul,mul_one]
    split
    · exact one S (by simp)
    next h =>
      by_contra! pos
      obtain ⟨v,hv⟩ := card_pos.mp pos
      exact h ⟨v,mem_inter.mpr ⟨sub (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩⟩

theorem reserve_growth (E : ℕ) (U A : Finset V) (sub : U ⊆ A) (L : List (Finset V))
    (one : ∀ S ∈ L, (U ∩ S).card ≤ 1) :
    E*U.card + E*reserve E L ≤ E*reserve E (A::L) + hits A L := by
  have p : (∑ v : V, if v ∈ U then E else 0) = E*U.card := by
    rw [← sum_filter,show univ.filter (fun v => v ∈ U) = U by ext; simp]
    simp [mul_comm]
  have q : (∑ v : V, if v ∈ U then load v L else 0) ≤ hits A L := by
    rw [← sum_filter,show univ.filter (fun v => v ∈ U) = U by ext; simp]
    exact hit_bound U A sub L one
  apply le_trans _ (Nat.add_le_add_left q (E*reserve E (A::L)))
  unfold reserve
  rw [← p,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [load]
  by_cases u : v ∈ U
  · simp only [ite_eq_left u,ite_eq_left (sub u)]
    by_cases r : load v L < E
    · rw [min_eq_right r.le,min_eq_right (by omega : 1 + load v L ≤ E),mul_add,mul_one]
      omega
    rw [min_eq_left (by omega : E ≤ load v L),min_eq_left (by omega : E ≤ 1 + load v L)]
    omega
  simp only [ite_eq_right u,zero_add,add_zero]
  exact Nat.mul_le_mul_left _ (min_le_min le_rfl (by omega))

theorem reserve_bound (E : ℕ) (L : List (Finset V)) :
    reserve E L ≤ E*Fintype.card V := by
  apply le_trans (sum_le_sum fun v _ => min_le_left E (load v L))
  simp [mul_comm]
end Contact
end Better.Balls
