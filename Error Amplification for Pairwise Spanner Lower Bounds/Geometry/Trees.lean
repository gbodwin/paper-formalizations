import Geometry.Grid
open SimpleGraph Finset Final
open scoped Classical
namespace Geometry.Grid
noncomputable section
variable {C D : Type} {a r k F H U : ℕ}
variable (g : Grid C D a r k F H U)
open Bundle

def inner : Bundle C (Hub D a r k) (Branch D a r k) H :=
  ⟨fun b => g.point b.2 (stage F b.1), hub, g.small⟩
abbrev Inner (C D : Type) (a r k H : ℕ) :=
  Node C (Hub D a r k) (Branch D a r k) H
def outer : Bundle (Inner C D a r k H) (Port D a r k) (Hub D a r k) U :=
  ⟨root,Prod.fst,g.big⟩
abbrev Total (C D : Type) (a r k H U : ℕ) :=
  Node (Inner C D a r k H) (Port D a r k) (Hub D a r k) U

def sel (w : Index D a r k F) (p : Port D a r k) := p = port (p.1,w.1)
def val (w : Index D a r k F) (s : Bool) (n : ℕ) : ℤ :=
  if s then w.1.1.2.val + ((F : ℤ)+n)*g.M w.1.1.1 else w.1.1.2.val - (n : ℤ)*g.M w.1.1.1

def anchor (w : Index D a r k F) (z : Hub D a r k) : ℤ :=
  if h : ∃ b, hub b = z then (g.color w).val (g.inner.foot h.choose) else 0

def middle (w : Index D a r k F) : Label (Hub D a r k) where
  val := fun z => if sel w z.1 then g.val w z.1.1 H else g.anchor w z
  side := fun z => sel w z.1 ∧ z.1.1 = false

def top (w : Index D a r k F) : Label (Port D a r k) where
  val := fun z => if sel w z then g.val w z.1 (H+U) else 0
  side := fun z => sel w z ∧ z.1 = false

def speed (w : Index D a r k F) (p : Port D a r k) :=
  if sel w p then g.M w.1.1.1 else g.M w.1.1.1 - 1

lemma selected (w : Index D a r k F) (b : Branch D a r k) (h : sel w (port b)) :
    (g.color w).val (g.inner.foot b) = g.val w b.1 0 ∧
    ((g.color w).side (g.inner.foot b) ↔ b.1 = false) := by
  obtain ⟨s,p⟩ := b
  have hg : p.1 = w.1.1 := congrArg (fun z => z.2.1) h
  have hd : w.1.1.1 = p.1.1 := congrArg Prod.fst hg.symm
  cases s
  · have hr : p.2.1 = w.1.2.1 := congrArg (fun z => z.2.2) h
    change g.height w.1.1.1 (g.point p 0) = g.val w false 0 ∧
      ((g.color w).side (g.point p 0) ↔ false = false)
    rw [g.on_track w p hd 0 (Nat.zero_le _),hd,g.level p _ (Nat.zero_le _)]
    simp [hg,hr,val]
  · have hr : p.2.2 = w.1.2.2 := congrArg (fun z => z.2.2) h
    change g.height w.1.1.1 (g.point p F) = g.val w true 0 ∧
      ((g.color w).side (g.point p F) ↔ true = false)
    rw [g.on_track w p hd F le_rfl,hd,g.level p _ le_rfl]
    simp [hg,hr,val,w.2.isLt.not_ge]

lemma inner_ok (w : Index D a r k F) :
    g.inner.Compatible (g.color w) (g.middle w) (g.M w.1.1.1) (fun b => g.speed w (port b)) := by
  intro b
  have hp := g.pos w.1.1.1
  change 0 ≤ _ ∧ _ ∧ (g.color w).val (g.inner.foot b) ≤ (g.middle w).val (hub b) + _ ∧
    (g.middle w).val (hub b) ≤ _ ∧ (_ → (_ ↔ (g.middle w).side (hub b)))
  have he : (hub b).1 = port b := rfl
  have hb : (port b).1 = b.1 := rfl
  by_cases hs : sel w (port b)
  · obtain ⟨hv,hc⟩ := g.selected w b hs
    simp only [middle,he,hb,speed,hv,hc,hs,true_and,ite_true]
    have hz : 0 ≤ (H : ℤ)*g.M w.1.1.1 := mul_nonneg (by omega) (by omega)
    refine ⟨by omega,le_rfl,?_,?_,fun _ => trivial⟩ <;> cases h : b.1 <;> simp [val] <;> linarith
  · have near : |(g.color w).val (g.inner.foot b) - g.anchor w (hub b)| ≤
        (H : ℤ)*(g.M w.1.1.1-1) := by
      have ex : ∃ c, hub c = hub b := ⟨b,rfl⟩
      rw [anchor,dite_eq_left ex]
      exact g.close _ b ex.choose ex.choose_spec.symm
    obtain ⟨u,v⟩ := abs_le.mp near
    simp only [middle,he,speed,ite_eq_right hs]
    exact ⟨by omega,by omega,by omega,by omega,fun hh => by omega⟩

lemma outer_ok (w : Index D a r k F) :
    g.outer.Compatible (g.inner.extend (g.color w) (g.middle w) (fun b => g.speed w (port b)))
      (g.top w) (g.M w.1.1.1) (fun z => g.speed w z.1) := by
  intro z
  have hp := g.pos w.1.1.1
  change 0 ≤ _ ∧ _ ∧ (g.middle w).val z ≤ (g.top w).val z.1 + _ ∧
    (g.top w).val z.1 ≤ (g.middle w).val z + _ ∧ (_ → ((g.middle w).side z ↔ (g.top w).side z.1))
  by_cases hs : sel w z.1
  · simp only [middle,top,speed,ite_eq_left hs]
    have hz : 0 ≤ (U : ℤ)*g.M w.1.1.1 := mul_nonneg (by omega) (by omega)
    refine ⟨by omega,le_rfl,?_,?_,fun _ => trivial⟩ <;>
      unfold val <;> split <;> push_cast <;> linarith
  · have far : |g.anchor w z| ≤ (U : ℤ)*(g.M w.1.1.1-1) := by
      unfold anchor
      split
      · next h => exact g.bound _ h.choose.2 h.choose.1
      · rw [abs_zero]; exact mul_nonneg (by omega) (by omega)
    obtain ⟨u,v⟩ := abs_le.mp far
    simp only [middle,top,speed,ite_eq_right hs]
    exact ⟨by omega,by omega,by omega,by omega,fun _ => trivial⟩
end
end Geometry.Grid
