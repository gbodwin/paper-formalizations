import Weighted
namespace BH
open Finset

def WeightedFamily (n p L b : ℕ) : Prop :=
  ∃ (V J : Type) (_ : Fintype V) (G : Graph V) (h : V → ℕ)
      (I : Finset J) (P : J → ℕ → V),
    Fintype.card V = n ∧ Undirected G ∧ (∀ v, h v ≤ L) ∧
    (∀ u v c, G u v c → h v = h u+1 ∨ h u = h v+1) ∧ I.card = p ∧
    (∀ j ∈ I, (∀ i ≤ L, h (P j i) = i) ∧ UniqueWeighted G L (P j)) ∧
    Set.InjOn (fun j => (P j 0,P j L)) I ∧
    (∀ u v s z, 0 < z → s+z ≤ L → ∀ T ⊆ I,
      (∀ j ∈ T, P j s = u ∧ P j (s+z) = v) → T.card*(z+1) ≤ L+1) ∧
    ∀ u s, s ≤ L → ∀ T ⊆ I, (∀ j ∈ T, P j s = u) → T.card ≤ b

theorem weighted_family {V : Type} [Fintype V] (a b k p : ℕ)
    (hp : p ≤ a*b) (hb : b ≤ a)
    (h r : V → ℕ) (hh : ∀ v, h v ≤ 2^k)
    (inj : ∀ u v, 0 < h u → h u = h v → r u = r v → u=v)
    (full : ∀ i ≤ 2^k, ∀ x < 2*(8*a), ∃ v, h v = i ∧ r v = x) :
    WeightedFamily (Fintype.card V) p (2^k) b := by
  classical
  obtain ⟨D,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin a))) (n:=b) (by simpa using hb)
  have enough : p ≤ ((univ : Finset (Fin a)) ×ˢ D).card := by simpa [size] using hp
  obtain ⟨I,hI,cnt⟩ := exists_subset_card_eq enough
  have points (j : Label (8*a)) (t : ℕ) : ∃ v, h v = min t (2^k) ∧
      r v = j.1.val + disp k j.2.val (min t (2^k)) := by
    apply full _ (min_le_right _ _)
    have := disp_le j.2.val (min_le_right t (2^k))
    omega
  let P := fun (j : Label a) t => (points (spread j) t).choose
  have allP (j : Label a) (t : ℕ) (ht : t ≤ 2^k) :
      h (P j t) = t ∧ onRoute k h r (spread j) (P j t) := by
    have pt : h (P j t) = t ∧ r (P j t) = (spread j).1.val + disp k (spread j).2.val t := by
      simpa only [P,min_eq_left ht] using (points (spread j) t).choose_spec
    refine ⟨pt.1,?_⟩
    unfold onRoute
    rw [pt.1]
    exact pt.2
  refine ⟨V,Label a,inferInstance,grid k (8*a) h r,h,I,P,rfl,undirected_grid _ _ _ _,hh,?_,cnt,?_,?_,?_,?_⟩
  · intro u v c e
    exact e.imp (fun x => x.1) (fun x => x.1)
  · exact fun j _ => ⟨fun i hi => (allP j i hi).1,unique_weighted inj (spread j) (P j) (allP j)⟩
  · intro i _ j _ he
    obtain ⟨e₀,e₁⟩ := Prod.mk.inj he
    have e (j : Label a) : r (P j 0) = j.1.val ∧
        r (P j (2^k)) = j.1.val + 8*j.2.val := by
      have a₀ := (allP j 0 (Nat.zero_le _)).2
      have a₁ := (allP j _ le_rfl).2
      simp only [onRoute,spread,(allP j 0 (Nat.zero_le _)).1,(allP j _ le_rfl).1,
        disp,range_zero,sum_empty,add_zero,total] at a₀ a₁
      exact ⟨a₀,a₁⟩
    have ei := e i
    have ej := e j
    rw [e₀,e₁] at ei
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro u v s z hz hsz T _ through
    by_cases ht : T.Nonempty
    · obtain ⟨j,hj⟩ := ht
      obtain ⟨rfl,rfl⟩ := through j hj
      refine weighted_load k h r (P j s) (P j (s+z)) z hz
        (by rw [(allP j s (by omega)).1,(allP j _ hsz).1]) (by omega) T ?_
      intro i hi
      obtain ⟨hu,hv⟩ := through i hi
      rw [←hu,←hv]
      exact ⟨(allP i s (by omega)).2,(allP i (s+z) hsz).2⟩
    · simp [not_nonempty_iff_eq_empty.mp ht]
  intro u s hs T sub through
  rw [←size]
  apply card_le_card_of_injOn Prod.snd (fun i hi => (mem_product.mp (hI (sub hi))).2)
  intro i hi j hj he
  have e (i) (hi : i ∈ T) : r u = i.1.val + disp k (8*i.2.val) (h u) := by
    rw [←through i hi]
    exact (allP i s hs).2
  have ei := e i hi
  have ej := e j hj
  rw [he] at ei
  exact Prod.ext (Fin.ext (by omega)) he
end BH
#print axioms BH.weighted_family
