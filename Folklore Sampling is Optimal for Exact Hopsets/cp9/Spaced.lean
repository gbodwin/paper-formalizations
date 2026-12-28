import Shortcut
namespace BH
open Sample Finset
abbrev Spaced (a : ℕ) := Fin (2*(8*a)*(8*a)) × Fin (8*a) × Fin a
def tag {a : ℕ} (j : Spaced a) : Tag (8*a) :=
  (j.1,j.2.1,⟨8*j.2.2.val,by have := j.2.2.isLt; omega⟩)

variable {V : Type} {a : ℕ}

theorem spaced_load (k : ℕ) (h r : V → ℕ) (y : V → ℤ) (u v : V)
    (z : ℕ) (hz : 0 < z) (hv : h v = h u+z) (hz' : z ≤ 2^k)
    (T : Finset (Spaced a))
    (mem : ∀ j ∈ T, track k h r y (tag j) u ∧ track k h r y (tag j) v) :
    T.card*z ≤ 2^k := by
  by_cases h1 : T.card ≤ 1
  · exact (Nat.mul_le_mul_right z h1).trans (by simpa using hz')
  have ne : T.Nonempty := card_pos.mp (by omega)
  let f := fun j : Spaced a => j.2.2.val
  obtain ⟨b,hb,hmin⟩ := T.exists_min_image f ne
  obtain ⟨c,hc,hmax⟩ := T.exists_max_image f ne
  have hcard : T.card ≤ (Icc (f b) (f c)).card := by
    apply card_le_card_of_injOn f (fun j hj => mem_Icc.mpr ⟨hmin j hj,hmax j hj⟩)
    intro i hi j hj he
    have hi' := (mem i hi).1
    have hj' := (mem j hj).1
    simp only [track,tag,onRoute] at hi' hj'
    unfold f at he
    rw [he] at hi'
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext he))
  rw [Nat.card_Icc] at hcard
  have hd : 8*f b ≤ 8*f c := by omega
  have hsum : disp k (8*f b) (h u+z) + disp k (8*f c) (h u) =
      disp k (8*f c) (h u+z) + disp k (8*f b) (h u) := by
    have m := mem b hb
    have m' := mem c hc
    simp only [track,onRoute,tag,hv] at m m'
    unfold f
    omega
  have hg := gap k (h u) z _ _ hz hd (recover _ _ _ _ _ hd hsum)
  have width : T.card + 2*f b ≤ 2*f c := by omega
  linarith only [hg,hd,Nat.mul_le_mul_right z width]

def UniqueRoute (E : V → V → Prop) (L : ℕ) (p : ℕ → V) :=
  (∀ i < L, E (p i) (p (i+1))) ∧
  ∀ u i j, Directed E (p 0) u i → Directed E u (p L) j → i+j = L ∧ u = p i

theorem unique_track {k w : ℕ} {h r : V → ℕ} {y : V → ℤ}
    (inj : ∀ u v, 0 < h u → h u = h v → r u = r v → y u = y v → u=v)
    (j : Tag w) (p : ℕ → V)
    (route : ∀ t ≤ 2^k, h (p t) = t ∧ track k h r y j (p t)) :
    UniqueRoute (arc k w h r y) (2^k) p := by
  let f := potential k w j.2.2.val h r
  have at_t (t : ℕ) (ht : t ≤ 2^k) : h (p t) = t ∧ r (p t) = j.2.1.val + disp k j.2.2.val t ∧
      y (p t) = j.1.val + rise k j.2.2.val t := by
    have a := route t ht
    simpa only [track,onRoute,a.1] using a
  have next (t) (ht : t < 2^k) : ∃ c, liftGraph k w h r y (p t) (p (t+1)) c ∧
      f (p (t+1)) = f (p t) + c := by
    have ht0 := at_t t ht.le
    have ht1 := at_t (t+1) ht
    have hr : r (p (t+1)) = r (p t) + step k (h (p t)) j.2.2.val := by
      rw [ht0.1, ht0.2.1, ht1.2.1, disp_succ, add_assoc]
    have e : Forward k w h r (p t) (p (t+1)) (weight k w (h (p t)) (step k (h (p t)) j.2.2.val)) :=
      ⟨by rw [ht0.1,ht1.1],_,hr,rfl⟩
    refine ⟨_,⟨e,?_⟩,(local_gap j.2.2 e).2.2.2.mpr hr⟩
    rw [ht1.2.2,ht0.2.2,ht0.1]
    unfold rise weight base
    rw [sum_range_succ]
    ring
  constructor
  · intro t ht
    obtain ⟨c,e,_⟩ := next t ht
    exact ⟨c,e⟩
  intro u i l q s
  have price := lift_price k w h r y
  obtain ⟨c,hc,eq⟩ := walk_exists _ _ _ _ next
  have pr := (telescopes price hc).2
  obtain ⟨c₁,h₁,e₁⟩ := path_cost price q
  obtain ⟨c₂,h₂,e₂⟩ := path_cost price s
  have cal := track_cal k h r y j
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
  · rw [hi'] at q ⊢
    have zero {x z : V} (a : Directed (arc k w h r y) x z 0) : z = x := by cases a; rfl
    exact zero q
  have hpos : 0 < h u := by omega
  have hp := route i (by omega)
  apply inj u _ hpos (hi.trans hp.1.symm)
  · rw [hu.1,hp.2.1,hi,hp.1]
  · rw [hu.2,hp.2.2,hi,hp.1]
end BH
#print axioms BH.spaced_load
#print axioms BH.unique_track
