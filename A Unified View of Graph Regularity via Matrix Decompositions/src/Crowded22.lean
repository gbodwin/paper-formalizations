import Greedy22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I]

def cap (L z : ℝ) := if |z| ≤ L then z else 0
def limit (L : ℝ) (b : Box U V) : Box U V := {b with c := cap L b.c}

theorem limit_val (L : ℝ) (b : Box U V) (p : U × V) :
    (limit L b).atP p = cap L (b.atP p) := by
  have h : (limit L b).hit p ↔ b.hit p := Iff.rfl
  simp only [Box.atP,h]
  split <;> simp [limit,cap]

theorem cap_sum (A : I → Box U V) (d : I → ℝ) (s : Finset I)
    {L : ℝ} (hn : 0 ≤ L) (p : U × V) :
    (∑ j, |(limit L (replace A d s j)).atP p|) ≤
      ((active A p).card + ((active A p).card:ℝ)^2)*L := by
  have h (z : ℝ) : |cap L z| ≤ L := by unfold cap; split <;> simp_all only [abs_zero]
  simp_rw [limit_val]
  rw [readout A d s p (fun z => |cap L z|) (by simp [cap])]
  let m := (active A p).card
  calc
    _ ≤ (∑ _i ∈ active A p, L) + ∑ _i ∈ active A p, ∑ _k ∈ active A p, L := by
      apply add_le_add (sum_le_sum fun _ _ => h _) (sum_le_sum ?_)
      intro i _
      apply sum_le_sum
      intro k _
      split
      · exact h _
      · exact hn
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

abbrev Crowds (A : I → Box U V) :=
  {s : Finset I // 2 < s.card ∧ ∃ p, active A p = s}

instance instCrowds (A : I → Box U V) : Fintype (Crowds A) := by unfold Crowds; infer_instance

def patch (A : I → Box U V) (f : U × V → ℝ) (s : Crowds A) : Box U V :=
  ⟨fun x => ∀ i ∈ s.val, (A i).row x, fun y => ∀ i ∈ s.val, (A i).col y,
    f (Classical.choose s.property.2)⟩

theorem patch_hit (A : I → Box U V) (f : U × V → ℝ) (s : Crowds A)
    (p : U × V) (h : ∀ x y, 2 < (active A x).card → active A x ⊆ active A y →
      active A x = active A y) :
    (patch A f s).hit p ↔ s.val = active A p := by
  constructor
  · intro hp
    have sub : s.val ⊆ active A p := fun i hi =>
      mem_filter.mpr ⟨mem_univ _,hp.1 i hi,hp.2 i hi⟩
    obtain ⟨q,e⟩ := s.property.2
    rw [← e] at sub ⊢
    exact h q p (e.symm ▸ s.property.1) sub
  · intro he
    have sub : ∀ i ∈ s.val, (A i).hit p := by
      rw [he]; exact fun i hi => (mem_filter.mp hi).2
    exact ⟨fun i hi => (sub i hi).1,fun i hi => (sub i hi).2⟩

theorem patch_sum (A : I → Box U V) (f : U × V → ℝ)
    (h : ∀ x y, 2 < (active A x).card → active A x ⊆ active A y →
      active A x = active A y)
    (hf : ∀ x y, active A x = active A y → f x = f y)
    (hl : ∀ p, (active A p).card ≤ 2 → f p = 0)
    (p : U × V) (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ s, g ((patch A f s).atP p) = g (f p) := by
  by_cases hp : 2 < (active A p).card
  · let s : Crowds A := ⟨active A p,hp,p,rfl⟩
    rw [sum_eq_single s]
    · rw [Box.atP,ite_eq_left ((patch_hit A f s p h).mpr rfl)]
      exact congrArg g (hf _ p (Classical.choose_spec s.property.2))
    · intro j _ hj
      have ht : ¬(patch A f j).hit p := fun he => hj (Subtype.ext ((patch_hit A f j p h).mp he))
      rw [Box.atP,ite_eq_right ht,hg]
    · simp
  · rw [hl _ (le_of_not_gt hp),hg]
    apply sum_eq_zero
    intro s _
    have hn : ¬(patch A f s).hit p := by
      intro he
      have hq := s.property.1
      rw [(patch_hit A f s p h).mp he] at hq
      exact hp hq
    rw [Box.atP,ite_eq_right hn,hg]

theorem same (A : I → Box U V) (d : I → ℝ) (s : Finset I) (L : ℝ)
    (p q : U × V) (h : active A p = active A q) :
    value A p - value (fun j => limit L (replace A d s j)) p =
    value A q - value (fun j => limit L (replace A d s j)) q := by
  have hv (x : U × V) : value A x = ∑ i ∈ active A x, (A i).c := by
    simp only [value,active,sum_filter,Box.atP]
  rw [hv,hv]
  simp only [value,limit_val]
  rw [readout A d s p (cap L) (by simp [cap]),readout A d s q (cap L) (by simp [cap]),h]

variable [Fintype U] [Fintype V] {u : U → ℝ} {v : V → ℝ}
theorem multi (hu : Prob u) (hv : Prob v) {r : ℕ} (hr : 0 < r)
    (A : I → Box U V) (hi : Fintype.card I ≤ r)
    {D : ℕ} (hd : ∀ p, (active A p).card ≤ D)
    (hac : ∀ x y, 2 < (active A x).card → active A x ⊆ active A y →
      active A x = active A y)
    {K : ℝ} (hk : (Fintype.card (Crowds A):ℝ) ≤ K*r)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ p, |value A p| ≤ C*√r) :
    Bound u v (value A) ((2+K+C+36*(D+(D:ℝ)^2)*(C+1))*r) := by
  let t := (C+1)*√r
  let L := 18*√r*t
  have hn : 0 < (√r:ℝ) := by positivity
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨d,s,hs,hl⟩ := raw A hr hi ht
  let B := fun j => limit L (replace A d s j)
  let f := fun p => value A p - value B p
  have low (p) (e : (active A p).card ≤ 2) : f p = 0 := by
    obtain ⟨eq,b⟩ := hl p e (show |value A p| < t by unfold t; linarith [hb p])
    apply sub_eq_zero.mpr
    rw [← eq]
    unfold value
    apply sum_congr rfl
    intro j _
    have he := (single_le_sum (f := fun j => |(replace A d s j).atP p|)
      (fun _ _ => abs_nonneg _) (mem_univ j)).trans b
    unfold B
    rw [limit_val,cap,ite_eq_left he]
  have hpatch := patch_sum A f hac (same A d s L) low
  let G := Sum.elim B (patch A f)
  have eq : value G = value A := by
    funext p
    have e := hpatch p id rfl
    simp only [id_eq] at e
    unfold value G
    rw [Fintype.sum_sum_type]
    change value B p + ∑ j, (patch A f j).atP p = value A p
    rw [e]
    unfold f
    ring
  have len : (Fintype.card (I ⊕ ((↥s × ↥s))) : ℝ) ≤ 2*r := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe]
    exact_mod_cast (show Fintype.card I+s.card*s.card ≤ 2*r by omega)
  let M := C*r + 2*(D+(D:ℝ)^2)*L
  have hm (p : U × V) : ∑ j, |(G j).atP p| ≤ M := by
    unfold G
    rw [Fintype.sum_sum_type]
    change (∑ j, |(B j).atP p|) + (∑ j, |(patch A f j).atP p|) ≤ M
    rw [hpatch p (fun z => |z|) abs_zero]
    have eb : ∑ j, |(B j).atP p| ≤ (D+(D:ℝ)^2)*L := by
      apply (cap_sum A d s hL p).trans
      have e : ((active A p).card:ℝ) ≤ D := by exact_mod_cast hd p
      exact mul_le_mul_of_nonneg_right (add_le_add e (pow_le_pow_left₀ (by positivity) e 2)) hL
    have eb' : |value B p| ≤ (D+(D:ℝ)^2)*L := (abs_sum_le_sum_abs _ _).trans eb
    have ep : √r ≤ (r:ℝ) := by
      nlinarith [sq_sqrt (show (0:ℝ) ≤ r by positivity),show (1:ℝ) ≤ r by exact_mod_cast hr]
    unfold M f
    linarith [mul_le_mul_of_nonneg_left ep hc,hb p,abs_sub (value A p) (value B p)]
  have hsum : ∑ i, vol u v (G i) ≤ M := by
    rw [sum_vol]
    calc
      _ ≤ ∑ x, ∑ y, u x*v y*M := sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hm _) (mul_nonneg (hu.1 _) (hv.1 _))
      _ = _ := by simp only [← sum_mul,← mul_sum,hv.2,hu.2,mul_one,one_mul]
  rw [← eq]
  apply (split_terms hu hv G).mono
  rw [Fintype.card_sum,Nat.cast_add]
  have he : L = 18*(C+1)*r := by
    unfold L t
    rw [show 18*√r*((C+1)*√r) = 18*(C+1)*(√r^2) by ring,sq_sqrt (by positivity)]
  refine (add_le_add (add_le_add len hk) hsum).trans ?_
  unfold M
  rw [he]
  exact le_of_eq (by ring)

theorem three (hu : Prob u) (hv : Prob v) {r : ℕ} (hr : 0 < r)
    (A : I → Box U V) (hi : Fintype.card I ≤ r)
    (hd : ∀ p, (active A p).card ≤ 3)
    {K : ℝ} (hk : (Fintype.card (Crowds A):ℝ) ≤ K*r)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ p, |value A p| ≤ C*√r) :
    Bound u v (value A) ((2+K+C+432*(C+1))*r) := by
  have ha (x y : U × V) (h : 2 < (active A x).card) (hs : active A x ⊆ active A y) :
      active A x = active A y := eq_of_subset_of_card_le hs ((hd y).trans h)
  apply (multi hu hv hr A hi hd ha hk hc hb).mono
  push_cast
  exact le_of_eq (by ring)
end Wrap
