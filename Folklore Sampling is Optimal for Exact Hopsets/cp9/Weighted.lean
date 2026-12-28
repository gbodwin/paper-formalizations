import Exact
namespace BH
open Finset
variable {V : Type} {a : ℕ}
def spread (j : Label a) : Label (8*a) :=
  (⟨j.1.val,by have := j.1.isLt; omega⟩,⟨8*j.2.val,by have := j.2.isLt; omega⟩)
theorem weighted_load (k : ℕ) (h r : V → ℕ) (u v : V)
    (z : ℕ) (hz : 0 < z) (hv : h v = h u+z) (hz' : z ≤ 2^k)
    (T : Finset (Label a))
    (mem : ∀ j ∈ T, onRoute k h r (spread j) u ∧ onRoute k h r (spread j) v) :
    T.card*(z+1) ≤ 2^k+1 := by
  by_cases h1 : T.card ≤ 1
  · exact (Nat.mul_le_mul_right (z+1) h1).trans (by simpa using Nat.add_le_add_right hz' 1)
  have ne : T.Nonempty := card_pos.mp (by omega)
  let f := fun j : Label a => j.2.val
  obtain ⟨b,hb,hmin⟩ := T.exists_min_image f ne
  obtain ⟨c,hc,hmax⟩ := T.exists_max_image f ne
  have hcard : T.card ≤ (Icc (f b) (f c)).card := by
    apply card_le_card_of_injOn f (fun j hj => mem_Icc.mpr ⟨hmin j hj,hmax j hj⟩)
    intro i hi j hj he
    have hi' := (mem i hi).1
    have hj' := (mem j hj).1
    simp only [spread,onRoute] at hi' hj'
    unfold f at he
    rw [he] at hi'
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext he)
  rw [Nat.card_Icc] at hcard
  have hd : 8*f b ≤ 8*f c := by omega
  have hsum : disp k (8*f b) (h u+z) + disp k (8*f c) (h u) =
      disp k (8*f c) (h u+z) + disp k (8*f b) (h u) := by
    have m := mem b hb
    have m' := mem c hc
    simp only [onRoute,spread,hv] at m m'
    unfold f
    omega
  have hg := gap k (h u) z _ _ hz hd (recover _ _ _ _ _ hd hsum)
  have width : T.card + 2*f b ≤ 2*f c := by omega
  linarith only [hg,hd,Nat.mul_le_mul_right (z+2) width,Nat.zero_le T.card]


def UniqueWeighted (G : Graph V) (L : ℕ) (p : ℕ → V) :=
  (∀ i < L, ∃ c, G (p i) (p (i+1)) c) ∧
  ∃ c, Shortest G (p 0) (p L) c ∧
  ∀ u i j c₁ c₂, Walk G (p 0) u c₁ i → Walk G u (p L) c₂ j → c₁+c₂ = c →
    i+j = L ∧ u = p i

theorem unique_weighted {k w : ℕ} {h r : V → ℕ}
    (inj : ∀ u v, 0 < h u → h u = h v → r u = r v → u=v)
    (j : Label w) (p : ℕ → V)
    (route : ∀ t ≤ 2^k, h (p t) = t ∧ onRoute k h r j (p t)) :
    UniqueWeighted (grid k w h r) (2^k) p := by
  let f := potential k w j.2.val h r
  have at_t (t : ℕ) (ht : t ≤ 2^k) : h (p t) = t ∧ r (p t) = j.1.val + disp k j.2.val t := by
    have a := route t ht
    simpa only [onRoute,a.1] using a
  have next (t) (ht : t < 2^k) : ∃ c, grid k w h r (p t) (p (t+1)) c ∧
      f (p (t+1)) = f (p t) + c := by
    have ht0 := at_t t ht.le
    have ht1 := at_t (t+1) ht
    have hr : r (p (t+1)) = r (p t) + step k (h (p t)) j.2.val := by
      rw [ht0.1, ht0.2, ht1.2, disp_succ, add_assoc]
    have e : Forward k w h r (p t) (p (t+1)) (weight k w (h (p t)) (step k (h (p t)) j.2.val)) :=
      ⟨by rw [ht0.1,ht1.1],_,hr,rfl⟩
    exact ⟨_,Or.inl e,(local_gap j.2 e).2.2.2.mpr hr⟩
  obtain ⟨c,hc,eq⟩ := walk_exists _ _ _ _ next
  have cal := calibrated k h r j
  refine ⟨fun t ht => ?_,c,⟨⟨_,hc⟩,?_⟩,?_⟩
  · obtain ⟨w,e,_⟩ := next t ht
    exact ⟨w,e⟩
  · intro w m hq
    have := (expand cal hq).1
    unfold f at eq
    omega
  intro u i l c₁ c₂ h₁ h₂ he
  have a := expand cal h₁
  have b := expand cal h₂
  have eq₁ : f u = f (p 0) + c₁ := by
    unfold f at *
    omega
  have eq₂ : f (p (2^k)) = f u + c₂ := by omega
  have start := route 0 (Nat.zero_le _)
  obtain ⟨hi,hu⟩ := a.2 eq₁ start.2
  have hl := (b.2 eq₂ hu).1
  rw [start.1,zero_add] at hi
  rw [(route _ le_rfl).1] at hl
  refine ⟨by omega,?_⟩
  by_cases hi' : i=0
  · rw [hi'] at h₁ ⊢
    have zero {x z : V} (a : Walk (grid k w h r) x z c₁ 0) : z = x := by cases a; rfl
    exact zero h₁
  have hpos : 0 < h u := by omega
  have hp := route i (by omega)
  apply inj u _ hpos (hi.trans hp.1.symm)
  rw [hu,hp.2,hi,hp.1]
end BH
#print axioms BH.weighted_load
#print axioms BH.unique_weighted
