import Details
import Figure
noncomputable section
set_option autoImplicit false
namespace BBW.Fig
-- The diamond uses the support of Figure 1 with different weights.
def before : M := ![![0,1,3,1],![1,0,1,0],![3,1,0,1],![1,0,1,0]]
def after : M := ![![0,1,2,1],![1,0,1,0],![2,1,0,1],![1,0,1,0]]
def lengths : M := ![![0,1,2,1],![1,0,1,2],![2,1,0,1],![1,2,1,0]]
def top : Path E 0 2 :=
  ⟨.cons (y := 1) (by decide) (.cons (by decide) (.nil _)),by simp [Walk.nodes]⟩
def bottom : Path E 0 2 :=
  ⟨.cons (y := 3) (by decide) (.cons (by decide) (.nil _)),by simp [Walk.nodes]⟩
def shortcut : Path E 0 2 := ⟨.cons (by decide) (.nil _),by simp [Walk.nodes]⟩

theorem tiedDiamond :
    Positive E (wt before) ∧ Positive E (wt after) ∧
    (∀ x y, E x y ↔ E y x) ∧
    (∀ x y, before x y = before y x ∧ after x y = after y x) ∧
    top ≠ bottom ∧ Shortest (wt before) top ∧ Shortest (wt before) bottom ∧
    Preserves E (wt after) (wt before) ∧ Extra.Common E (wt before) (wt after) 1 ∧
    Shortest (wt after) shortcut ∧ ¬ Shortest (wt before) shortcut ∧
    ¬ Preserves E (wt before) (wt after) := by
  have b : Valid before lengths := by unfold Valid; decide
  have a : Valid after lengths := by unfold Valid; decide
  have all : Preserves E (wt after) (wt before) := by
    intro x y p s
    apply Cert.transfer (lab b y) (lab a y) (pos b) _ p s
    intro u v e _ t
    simp only [wt,← Nat.cast_add,Nat.cast_inj] at *
    exact (show ∀ y u v, E u v → lengths y u = before u v + lengths y v →
      lengths y u = after u v + lengths y v by decide) y u v e t
  have sh : Shortest (wt after) shortcut := by
    intro q
    apply le_trans _ (Cert.lower (lab a 2) q.val).2
    simp only [shortcut,Walk.cost,wt,add_zero]
    exact le_rfl
  have lt : top.val.cost (wt before) < shortcut.val.cost (wt before) := by
    change ((1:ℕ):ℝ) + (((1:ℕ):ℝ)+0) < ((3:ℕ):ℝ)+0
    norm_num
  refine ⟨pos b,pos a,by decide,by decide,?_,?_,?_,all,Extra.fromAll all,sh,
    fun s => lt.not_ge (s top),fun s => lt.not_ge (s shortcut sh top)⟩
  · intro h
    have eq := congrArg (fun p => p.val.nodes) h
    simp [top,bottom,Walk.nodes] at eq
  · intro q
    apply le_trans _ (Cert.lower (lab b 2) q.val).2
    change ((1:ℕ):ℝ) + (((1:ℕ):ℝ)+0) ≤ ((2:ℕ):ℝ)
    norm_num
  · intro q
    apply le_trans _ (Cert.lower (lab b 2) q.val).2
    change ((1:ℕ):ℝ) + (((1:ℕ):ℝ)+0) ≤ ((2:ℕ):ℝ)
    norm_num
end BBW.Fig

namespace BBW.Cycles.Undirected
variable {N : ℕ} {d : ℝ}
theorem extraCharge {x y : Node N 5} (p : Walk U x y) (hd : 3*t (0 : Level N) ≤ d) :
    p.cost (g false) ≤ p.cost (flat d) ∧
    (x.1 ≠ y.1 → p.cost (g false) + (d - 3*t (0 : Level N)) ≤ p.cost (flat d)) := by
  induction p with
  | nil => simp [Walk.cost]
  | @cons a b z e q ih =>
    rw [Walk.cost,Walk.cost]
    by_cases eq : a.1 = b.1
    · simp only [g,flat,eq,ite_true]
      constructor
      · exact add_le_add le_rfl ih.1
      · intro ne
        rw [add_assoc]
        exact add_le_add le_rfl (ih.2 ne)
    simp only [g,flat,eq,ite_false,c,Bool.false_eq_true]
    constructor
    · exact add_le_add hd ih.1
    · intro _
      linarith [ih.1]

/-- §3.3. A single threshold works for all adjacent levels. -/
theorem largeApprox (N : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ d ≥ B, Positive (@U N) (flat d) ∧
    ∀ ⦃i j : Level N⦄ (h : Next i j) (x : Fin 5),
      Shortest (flat d) (blue pent True h x) ∧
      ¬ Shortest (flat d) (red pent True h x) ∧
      Approx a (flat d) (red pent True h x) := by
  let z := (0 : Level N)
  have pz := tpos z
  have pa := sub_pos.mpr ha
  refine ⟨max (3*t z) (t z/(a-1)),lt_of_lt_of_le (by linarith : 0 < 3*t z)
    (le_max_left _ _),?_⟩
  intro d hd
  obtain ⟨l,r⟩ := max_le_iff.mp hd
  constructor
  · intro x y _
    unfold flat
    split
    · exact tpos _
    · linarith
  intro i j h x
  have lt : i < j := by change i.val < j.val; unfold Next at h; omega
  have sh : Shortest (flat d) (blue pent True h x) := by
    intro q
    have e := (extraCharge q.val l).2 lt.ne
    have orig := (lemma31 h x).1 q
    rw [blueCost] at orig
    change 3*t z + 2*t j ≤ _ at orig
    simp [blue,Walk.cost,flat,lt.ne]
    change _ + (d - 3*t z) ≤ _ at e
    linarith
  refine ⟨sh,?_,(approx_iff_distance (by linarith : 0 ≤ a) _ _ sh).mpr
    (large h x ha ?_)⟩
  · intro bad
    have e := bad (blue pent True h x)
    simp [blue,red,Walk.cost,flat,lt.ne] at e
    linarith [ratio h,tpos j]
  · rw [mul_comm]
    exact (anti (Fin.zero_le j)).trans ((div_le_iff₀ pa).mp r)
end BBW.Cycles.Undirected
