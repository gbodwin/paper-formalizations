import PartialEFT.Seal
import PartialEFT.Direction

namespace PartialEFT.Suzuki.Return
open scoped Pointwise

theorem cert (i : ℕ) (hi : i < 1024) : test book i = true :=
  verified i (Nat.zero_le _) hi

variable {K : Type} [Field K] [CharP K 2] (T : Twist K)

/-- Every finite word returning the apex sends the other vector back into
the specified block and the Suzuki orbit. No finiteness bound on words. -/
theorem return_word (r : List (Generator K)) {a : K} (na : a ≠ 0)
    (h : word T r (unit K 0) = a • unit K 0) : Returns T (word T r (unit K 1)) :=
  conditional cert r na h

variable [Finite K]

noncomputable def perm (g : Generator K) : Equiv.Perm (Space K) :=
  Equiv.ofBijective (act T g) (Finite.injective_iff_bijective.mp (act_injective T g))

/-- Projective Wilson generators, allowing arbitrary nonzero common scalars. -/
noncomputable def ambient : Subgroup (Equiv.Perm (Space K)) :=
  Subgroup.closure (Set.range (perm T))

omit [CharP K 2] [Finite K] in
theorem append (r s : List (Generator K)) (z : Space K) :
    word T (r++s) z = word T r (word T s z) := by
  induction r with
  | nil => rfl
  | cons g r ih => rw [List.cons_append,word,ih,word]

theorem realization (g : ambient T) :
    ∃ r, ∀ z : Space K, g • z = word T r z := by
  let P := fun (a : Equiv.Perm (Space K)) => ∃ r, ∀ z, a z = word T r z
  have mul : ∀ x y, P x → P y → P (x*y) := by
    rintro x y ⟨r,u⟩ ⟨s,v⟩
    exact ⟨r++s,fun z => by rw [Equiv.Perm.mul_apply,u,v,append]⟩
  have one : P 1 := ⟨[],fun _ => rfl⟩
  have inv : ∀ x, P x → P x⁻¹ := by
    intro x h
    have p : ∀ n : ℕ, P (x^n) := by
      intro n
      induction n with
      | zero => rwa [pow_zero]
      | succ n ih => rw [pow_succ]; exact mul _ _ ih h
    have a : x^(orderOf x - 1) = x⁻¹ := by
      apply mul_right_cancel (b := x)
      rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos x),pow_orderOf_eq_one,inv_mul_cancel]
    rw [← a]
    exact p _
  have e : P g.val := by
    apply Subgroup.closure_induction (k := Set.range (perm T)) (p := fun x _ => P x) _ one
      (fun x y _ _ => mul x y) (fun x _ => inv x) g.property
    rintro _ ⟨a,rfl⟩
    exact ⟨[a],fun _ => rfl⟩
  exact e

omit [CharP K 2] [Finite K] in
theorem axis0 {z : Space K} (hz : z ∈ axes K 1) : z = z 0 • unit K 0 := by
  funext j
  by_cases e : j=0
  · subst j; simp [unit]
  · have h : j.val ≠ 0 := fun t => e (Fin.ext t)
    simp [unit,h,hz j (by omega)]

omit [CharP K 2] [Finite K] in
theorem word_scalar (r : List (Generator K)) (a : K) (z : Space K) :
    word T r (a • z) = a • word T r z := by
  induction r with
  | nil => rfl
  | cons g r ih => rw [word,ih,act_scalar,word]

theorem apex (g : ambient T) (hg : g • axes K 1 = axes K 1) :
    ∃ a : K, a ≠ 0 ∧ g • unit K 0 = a • unit K 0 := by
  have z : unit K 0 ∈ axes K 1 := fun j hj => ite_eq_right (by omega)
  have h : g • unit K 0 ∈ axes K 1 := hg ▸ Set.smul_mem_smul_set z
  obtain ⟨r,e⟩ := realization T g
  have zero : g • (0 : Space K) = 0 := by
    simpa [e] using word_scalar T r 0 (unit K 0)
  refine ⟨_,?_,axis0 h⟩
  intro bad
  have eq := axis0 h
  rw [bad,zero_smul] at eq
  have b := MulAction.injective g (eq.trans zero.symm)
  have := congrFun b 0
  simp [unit] at this

theorem stabilizer (g : ambient T) (hg : g • axes K 1 = axes K 1) :
    Returns T (g • unit K 1) := by
  obtain ⟨r,e⟩ := realization T g
  obtain ⟨a,ha,h⟩ := apex T g hg
  rw [e] at h ⊢
  exact return_word T r ha h

end PartialEFT.Suzuki.Return
