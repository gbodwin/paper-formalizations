import Assembly
import Parent

namespace Balanced
open Certified Notes Sketch Finset
variable {n : ℕ} {E : EdgeList n} {e : ℚ} {t : Parent n}

/-- The same rational sketch can be read directly on every refined pair. -/
theorem refined_coeff {Q : Parts (V n)} (hv : Valid E e t) (hr : Refines Q t.classes) :
    OnBlocks (embed t.B) Q (fun p => (coeff t.B p:ℝ)) := by
  have hb := hv.2.2.2.2.1
  intro U hu W hw x hx y hy
  obtain ⟨S,hs,hU⟩ := hr U hu
  obtain ⟨T,ht,hW⟩ := hr W hw
  have hn : U.Nonempty ∧ W.Nonempty := ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  rw [hb _ hs _ ht _ (hU hx) _ (hW hy)]
  simp only [coeff,dite_eq_left hn]
  exact (hb _ hs _ ht _ (hU (min'_mem U hn.1)) _ (hW (min'_mem W hn.2))).symm

def finish (e : ℚ) (t : Parent n) := refineOrdered (scale e) t.classes

def graph11 (E : EdgeList n) (e : ℚ) := finish e (parent E e)

/-- A reusable certificate. The cardinality variable counts only full parts. -/
def Refined (E : EdgeList n) (e : ℚ) (t : Parent n) (o : Output (V n)) :=
  Exact o t.classes ∧ o.size = width n (scale e) t.classes.card ∧
  o.full.card ≤ scale e * t.classes.card ∧ o.exceptional.card * scale e ≤ n ∧
  OnBlocks (embed t.B) o.full (fun p => (coeff t.B p:ℝ)) ∧
  topCut (o.full.card^2) (adj (graph E) - embed t.B) ≤ (e:ℝ)^2/4 * F (adj (graph E)) ∧
  total (adj (graph E)) o.full < (e:ℝ)^2/4 * (n:ℝ)^2

theorem finish_spec [NeZero n] (he : 0 < e) (hv : Valid E e t) :
    Refined E e t (finish e t) := by
  have hm : 0 < scale e := by unfold scale; omega
  obtain ⟨hx,hk,hl⟩ := ordered_spec hv.1 hm
  have hb := refined_coeff hv hx.2.2.2.1
  have hsize : (finish e t).full.card^2 ≤ demand (scale e) t.j :=
    Nat.pow_le_pow_left (hk.trans (Nat.mul_le_mul_left _ hv.2.1)) _
  have hr := hv.2.2.2.2.2
  rw [embed_matrix] at hr
  refine ⟨hx,by simp [finish,refineOrdered,assemble,V],hk,by simpa only [finish,V,Fintype.card_fin] using hl,
    hb,(cut_mono _ hsize).trans hr,?_⟩
  have hp : 0 < (e:ℝ) := by exact_mod_cast he
  simpa only [finish,V,Fintype.card_fin] using discrepancy_bound (graph E) hx.1.1 hb
    (show 0 < (e:ℝ)^2/4 by positivity) hsize hr

theorem graph_certificate [NeZero n] (E : EdgeList n) (he : 0 < e) :
    Valid E e (parent E e) ∧ Refined E e (parent E e) (graph11 E e) :=
  ⟨parent_valid E he,finish_spec he (parent_valid E he)⟩

theorem counts [NeZero n] (he : 0 < e) (hv : Valid E e t) :
    let o := finish e t
    0 < o.full.card ∧ o.full.card ≤ tower (5 * equalRounds e + 1) ∧
    (o.exceptional.card:ℝ) < (e:ℝ)*n ∧
    ((irregular (adj (graph E)) o.full e).card:ℝ) ≤ (e:ℝ) * (o.full.card:ℝ)^2 := by
  let o := finish e t
  let m := scale e
  let r := equalRounds e
  obtain ⟨hx,_,hk,hl,_,_,ht⟩ := finish_spec he hv
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcount : o.exceptional.card + o.full.card * o.size = n := by
    simpa only [V,Fintype.card_fin] using hx.balance
  have hs : m = r+2 := scale_eq e
  have half : n ≤ 2 * (o.full.card * o.size) := by
    have h2 := Nat.mul_le_mul_left o.exceptional.card (show 2 ≤ m by omega)
    change o.exceptional.card * m ≤ n at hl
    omega
  have ep : 0 < (e:ℝ) := by exact_mod_cast he
  refine ⟨?_,?_,?_,?_⟩
  · change 0 < o.full.card
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at half
    omega
  · have hstart : m ≤ tower (r+1) := hs.le.trans (tower_start (r+1))
    have hs' := tower_steps hstart r
    rw [show 5 * equalRounds e + 1 = r + 1 + 4*r by unfold r; omega]
    exact hk.trans ((Nat.mul_le_mul_left m (hv.2.1.trans
      (Nat.pow_le_pow_right (by decide) hv.2.2.1))).trans hs')
  · apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ m by positivity)
    calc
      _ ≤ (n:ℝ) := by exact_mod_cast hl
      _ < _ := by
        have hv' := mul_lt_mul_of_pos_right (multiplier ep) (show 0 < (n:ℝ) by exact_mod_cast hn)
        rw [← scale_eq e] at hv'
        change 1 * _ < (e:ℝ) * (m:ℝ) * _ at hv'
        linarith
  · have hh : (n:ℝ) ≤ 2 * ((o.full.card:ℝ)*o.size) := by exact_mod_cast half
    have hd : 0 < (o.size:ℝ) := by exact_mod_cast hx.2.2.1
    apply le_of_mul_le_mul_right _ (show 0 < (o.size:ℝ)^2 by positivity)
    apply le_of_mul_le_mul_left _ ep
    rw [← mul_assoc (e:ℝ) _ ((o.size:ℝ)^2)]
    calc
      _ ≤ total (adj (graph E)) o.full := uniform_mass _ _ hx.2.1 _
      _ ≤ (e:ℝ)^2/4 * (n:ℝ)^2 := ht.le
      _ ≤ (e:ℝ)^2/4 * (2 * ((o.full.card:ℝ)*o.size))^2 := by gcongr
      _ = _ := by ring

/-- All conclusions of Notes.theorem11 on the returned data. -/
theorem graph11_spec [NeZero n] (E : EdgeList n) (he : 0 < e) :
    let o := graph11 E e
    Proper o.full ∧ Uniform o.full o.size ∧ 0 < o.size ∧ 0 < o.full.card ∧
    o.full.card ≤ tower (5 * equalRounds e + 1) ∧
    ((leftover o.full).card:ℝ) < (e:ℝ) * Fintype.card (V n) ∧
    ((irregular (adj (graph E)) o.full e).card:ℝ) ≤ (e:ℝ) * (o.full.card:ℝ)^2 := by
  obtain ⟨hv,hr⟩ := graph_certificate E he
  obtain ⟨hp,hk,hl,hi⟩ := counts he hv
  have hx := hr.1
  refine ⟨hx.1,hx.2.1,hx.2.2.1,hp,hk,?_,hi⟩
  rw [← hx.2.2.2.2.1]
  simpa only [graph11,V,Fintype.card_fin] using hl
end Balanced
