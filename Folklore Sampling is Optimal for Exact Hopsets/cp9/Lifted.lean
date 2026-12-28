import Transfer
namespace BH
open Finset Sample

def rise (k d t : ℕ) := ∑ i ∈ range t, cost k i (step k i d)
def base (w : ℕ) : ℤ := 1 + 2*(w:ℤ)*w

theorem rise_bound (k d t : ℕ) (ht : t ≤ 2^k) :
    0 ≤ rise k d t ∧ rise k d t ≤ 2*(d:ℤ)*d := by
  have zero (i) : cost k i 0 = 0 := by simp [cost]
  have upper (i) : cost k i (step k i d) ≤ 2*(d:ℤ)*step k i d := by
    have hs := slope k i d 0
    simp only [zero,Nat.cast_zero] at hs
    linarith [abs_nonneg (0-(step k i d:ℤ))]
  refine ⟨sum_nonneg (fun i _ => cost_nonneg _ _ _),?_⟩
  apply (sum_le_sum (s:=range t) (fun i _ => upper i)).trans
  rw [← mul_sum,← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast disp_le d ht

variable {V : Type} {w k : ℕ} {h r : V → ℕ} {y : V → ℤ}

def liftGraph (k w : ℕ) (h r : V → ℕ) (y : V → ℤ) : Graph V :=
  fun u v c => Forward k w h r u v c ∧ y v = y u + c - base w

def arc (k w : ℕ) (h r : V → ℕ) (y : V → ℤ) : V → V → Prop :=
  fun u v => ∃ c, liftGraph k w h r y u v c

theorem arc_layer (k w : ℕ) (h r : V → ℕ) (y : V → ℤ) : Layered (arc k w h r y) h :=
  fun _ _ ⟨_,a⟩ => a.1.1

theorem lift_price (k w : ℕ) (h r : V → ℕ) (y : V → ℤ) :
    Priced (liftGraph k w h r y) (arc k w h r y) (fun v => (h v : ℤ)*base w + y v) := by
  refine ⟨?_,fun e => e⟩
  intro u v c e
  refine ⟨⟨c,e⟩,?_⟩
  rw [e.1.1,Nat.cast_add,Nat.cast_one,e.2]
  ring

abbrev Tag (w : ℕ) := Fin (2*w*w) × Label w

def track (k : ℕ) (h r : V → ℕ) (y : V → ℤ) (j : Tag w) (v : V) :=
  onRoute k h r j.2 v ∧ y v = j.1.val + rise k j.2.2.val (h v)

theorem track_load (k w : ℕ) (h r : V → ℕ) (y : V → ℤ) (hh : ∀ u, h u ≤ 2^k)
    (e : V × V) : ∑ j : Tag w, charge h (track k h r y j) 0 e ≤ 5*2^k := by
  classical
  let S := (univ : Finset (Tag w)).filter fun j => track k h r y j e.1
  have eq : ∑ j : Tag w, charge h (track k h r y j) 0 e =
      ∑ j ∈ S, charge h (track k h r y j) 0 e := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases ha : track k h r y j e.1
    · simp only [ha,↓reduceIte]
    · simp [ha,charge]
  rw [eq]
  apply le_trans _ (load_bound (w:=w) k h r hh e)
  apply sum_le_sum_of_injOn Prod.snd _ (subset_univ _) _ (by intros; omega)
  · intro i hi j hj he
    have a := (mem_filter.mp hi).2.2
    have b := (mem_filter.mp hj).2.2
    rw [he] at a
    exact Prod.ext (Fin.ext (by omega)) he
  · intro i _
    unfold charge track
    split_ifs <;> grind

theorem track_cal (k : ℕ) (h r : V → ℕ) (y : V → ℤ) (j : Tag w) :
    Calibration (liftGraph k w h r y) h (track k h r y j) (potential k w j.2.2.val h r) := by
  refine ⟨fun e => (local_gap j.2.2 e.1).2.1,?_⟩
  intro u v c e ht hu
  have a := (calibrated k h r j.2).tight (.inl e.1) ht hu.1
  refine ⟨a.1,a.2,?_⟩
  have dx := (local_gap j.2.2 e.1).2.2.2.mp ht
  obtain ⟨x,hx,rfl⟩ := e.1.2
  have := Nat.add_left_cancel (hx.symm.trans dx)
  rw [e.2,hu.2,a.1,this]
  unfold weight base rise
  rw [sum_range_succ]
  ring

theorem arc_lower (k w : ℕ) (h r : V → ℕ) (y : V → ℤ) (hh : ∀ v, h v ≤ 2^k)
    (full : ∀ i ≤ 2^k, ∀ x < 2*w, ∀ z : ℤ, 0 ≤ z → z < 4*(w:ℤ)*w → ∃ v, h v = i ∧ r v = x ∧ y v = z)
    (D : ℕ) (H : Finset (V × V)) (sol : Shortcut (arc k w h r y) H D) :
    2*w*w*(w*w)*2^k ≤ 2*w*w*(w*w)*D + H.card*(5*2^k) := by
  have pack := packing (h:=h) (L:=2^k) (priced_shortcuts (lift_price k w h r y) sol) (fun j : Tag w => track k h r y j)
    (load := track_load k w h r y hh)
  simp only [Tag,Label,Fintype.card_prod,Fintype.card_fin] at pack
  apply pack
  intro j
  let f := potential k w j.2.2.val h r
  have points (t : ℕ) : ∃ v, h v = min t (2^k) ∧
      r v = j.2.1.val + disp k j.2.2.val (min t (2^k)) ∧
      y v = j.1.val + rise k j.2.2.val (min t (2^k)) := by
    have rb := rise_bound k j.2.2.val _ (min_le_right t (2^k))
    have hj : (j.1.val:ℤ) < 2*(w:ℤ)*w := by exact_mod_cast j.1.isLt
    have hd : (j.2.2.val:ℤ) < w := by exact_mod_cast j.2.2.isLt
    apply full _ (min_le_right _ _)
    · have := disp_le j.2.2.val (min_le_right t (2^k)); omega
    · omega
    · nlinarith
  let p := fun t => (points t).choose
  have at_t (t) (ht : t ≤ 2^k) : h (p t) = t ∧ r (p t) = j.2.1.val + disp k j.2.2.val t ∧ y (p t) = j.1.val + rise k j.2.2.val t := by
    simpa only [min_eq_left ht,p] using (points t).choose_spec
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
  obtain ⟨c,hc,eq⟩ := walk_exists _ _ _ _ next
  have start := at_t 0 (Nat.zero_le _)
  exact ⟨f,p 0,p (2^k),c,track_cal k h r y j,by unfold track onRoute; rw [start.1]; exact start.2,
    start.1,(at_t _ le_rfl).1,hc,eq⟩
end BH
#print axioms BH.arc_lower

#print axioms BH.track_load
#print axioms BH.track_cal
