import Spaced
namespace BH
open Sample Finset
/-- The path family uses L+1 layers. The characterization of uniqueness
in UniqueRoute quantifies every vertex on any competing route. A pair with
heights s and s+z on one path has directed hop distance exactly z. -/
def Family (n p L : ℕ) : Prop :=
  ∃ (V J : Type) (_ : Fintype V) (E : V → V → Prop) (h : V → ℕ)
      (I : Finset J) (P : J → ℕ → V),
    Fintype.card V = n ∧ Layered E h ∧ (∀ v, h v ≤ L) ∧ I.card = p ∧
    (∀ j ∈ I, (∀ i ≤ L, h (P j i) = i) ∧ UniqueRoute E L (P j)) ∧
    Set.InjOn (fun j => (P j 0,P j L)) I ∧
    ∀ u v s z, 0 < z → s+z ≤ L → ∀ T ⊆ I,
      (∀ j ∈ T, P j s = u ∧ P j (s+z) = v) → T.card*z ≤ L

theorem family_grid {V : Type} [Fintype V] (a k p : ℕ) (hp : p ≤ a^4)
    (h r : V → ℕ) (y : V → ℤ) (hh : ∀ v, h v ≤ 2^k)
    (inj : ∀ u v, 0 < h u → h u = h v → r u = r v → y u = y v → u=v)
    (full : ∀ i ≤ 2^k, ∀ x < 2*(8*a), ∀ z : ℤ, 0 ≤ z → z < 4*(8*a:ℤ)*(8*a) →
        ∃ v, h v = i ∧ r v = x ∧ y v = z) :
    Family (Fintype.card V) p (2^k) := by
  classical
  let w := 8*a
  have enough : p ≤ (univ : Finset (Spaced a)).card := by
    simp only [Spaced,card_univ,Fintype.card_prod,Fintype.card_fin]
    linarith only [hp,Nat.zero_le (a^4)]
  obtain ⟨I,_,cnt⟩ := exists_subset_card_eq enough
  have points (j : Tag w) (t : ℕ) : ∃ v, h v = min t (2^k) ∧
      r v = j.2.1.val + disp k j.2.2.val (min t (2^k)) ∧
      y v = j.1.val + rise k j.2.2.val (min t (2^k)) := by
    have rb := rise_bound k j.2.2.val _ (min_le_right t (2^k))
    have hj : (j.1.val:ℤ) < 2*(w:ℤ)*w := by exact_mod_cast j.1.isLt
    have hd : (j.2.2.val:ℤ) < w := by exact_mod_cast j.2.2.isLt
    apply full _ (min_le_right _ _)
    · have := disp_le j.2.2.val (min_le_right t (2^k))
      unfold w at *
      omega
    · omega
    · unfold w at *
      push_cast at *
      nlinarith
  let P := fun (j : Spaced a) t => (points (tag j) t).choose
  have allP (j : Spaced a) (t : ℕ) (ht : t ≤ 2^k) :
      h (P j t) = t ∧ track k h r y (tag j) (P j t) := by
    have pt : h (P j t) = t ∧ r (P j t) = (tag j).2.1.val + disp k (tag j).2.2.val t ∧
        y (P j t) = (tag j).1.val + rise k (tag j).2.2.val t := by
      simpa only [P,min_eq_left ht] using (points (tag j) t).choose_spec
    refine ⟨pt.1,?_⟩
    unfold track onRoute
    rw [pt.1]
    exact pt.2
  refine ⟨V,Spaced a,inferInstance,arc k w h r y,h,I,P,rfl,arc_layer _ _ _ _ _,hh,cnt,?_,?_,?_⟩
  · exact fun j _ => ⟨fun i hi => (allP j i hi).1,unique_track inj (tag j) (P j) (allP j)⟩
  · intro i _ j _ he
    obtain ⟨e₀,e₁⟩ := Prod.mk.inj he
    have extract (j : Spaced a) (t) (ht : t ≤ 2^k) := (allP j t ht).2
    have e (j : Spaced a) : r (P j 0) = j.2.1.val ∧ y (P j 0) = j.1.val ∧
        r (P j (2^k)) = j.2.1.val + 8*j.2.2.val := by
      have a₀ := extract j 0 (Nat.zero_le _)
      have a₁ := (extract j _ le_rfl).1
      simp only [track,onRoute,tag,(allP j 0 (Nat.zero_le _)).1,(allP j _ le_rfl).1,
        rise,disp,range_zero,sum_empty,add_zero,total] at a₀ a₁
      exact ⟨a₀.1,a₀.2,a₁⟩
    have ei := e i
    have ej := e j
    rw [e₀,e₁] at ei
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · intro u v s z hz hsz T _ through
    by_cases ht : T.Nonempty
    · obtain ⟨b,hb⟩ := ht
      obtain ⟨rfl,rfl⟩ := through b hb
      refine spaced_load k h r y (P b s) (P b (s+z)) z hz (by rw [(allP b s (by omega)).1,(allP b _ hsz).1]) (by omega) T ?_
      · intro j hj
        obtain ⟨hu,hv⟩ := through j hj
        rw [←hu,←hv]
        exact ⟨(allP j s (by omega)).2,(allP j (s+z) hsz).2⟩
    · simp [not_nonempty_iff_eq_empty.mp ht]
end BH
#print axioms BH.family_grid
