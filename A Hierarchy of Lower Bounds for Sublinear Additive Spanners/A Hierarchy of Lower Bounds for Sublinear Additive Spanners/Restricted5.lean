import Preserve5
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (B : Basis V left right A d r) {f : ℕ → ℝ}

open Hierarchy.High Fintype

theorem restricted [Nonempty V] {W : Type} {s : ℕ}
    (g : Upper.Girth (masked B (fun _ => True)) γ)
    (ι : V ↪ W) (O : High.Oracle W γ f s) (hf : f d < ((d+2*r:ℕ):ℝ)) :
    A.card ≤ s := by
  let H (b : ↥A → Bool) := Pad.graph ι (sample B b)
  have high (b : ↥A → Bool) : Upper.Girth (H b) γ := by
    apply pad_high
    apply subGirth g
    exact fun u v e => ⟨B.mono (predicate b) _ (fun _ _ => trivial) u v e.1,e.2⟩
  have transfer (a b : ↥A → Bool) (eq : O.encode (H a).simple = O.encode (H b).simple)
      (q : ↥A) (ha : a q = true) : b q = true := by
    let x := left q.val.1
    let y := right q.val.2
    have p : Shortest (H a) (ι x) (ι y) d := Pad.shortest ι (shortest B q ((values a q).mpr ha))
    obtain ⟨reach,l⟩ := shortest_iff.mp p
    obtain ⟨z,hz,hu⟩ := O.stretch (H a).simple (high a) _ _ reach
    rw [l] at hu
    rw [eq] at hz
    obtain ⟨r,h⟩ := O.sound (H b).simple (high b) _ _ _ hz
    obtain ⟨w,lw⟩ := r.exists_walk_length_eq_dist
    have v : Walk (sample B b).adj x y w.length := by
      have w' : Walk (H b).adj (ι x) (ι y) w.length := fromMathlib w
      simpa only [Pad.cancel] using w'.map (U := (sample B b).adj) (Pad.back ι)
        (fun _ _ u => u.2.2)
    by_contra he
    have gap := slow B q v
    rw [ite_eq_right (mt (values b q).mp he),lw] at gap
    exact (not_le_of_gt ((h.trans hu).trans_lt hf)) (by exact_mod_cast gap)
  have inj : Function.Injective (fun b => O.encode (H b).simple) := by
    intro a b e
    funext q
    exact Bool.eq_iff_iff.mpr ⟨transfer a b e q,transfer b a e.symm q⟩
  have l := card_le_of_injective _ inj
  simp only [Bits, card_fun,card_bool,card_fin,Fintype.card_coe] at l
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l

theorem retainOne (q : ↥A) :
    Shortest (masked B (· = q.val)) (left q.val.1) (right q.val.2) d :=
  shortest B q rfl

theorem firstGirth {H : Graph V} (g : Tall H γ) (e : B.mask (fun _ => True) = H.adj) :
    Upper.Girth (masked B (fun _ => True)) γ := by
  have y : Upper.Girth H γ :=
    le_trans (by exact_mod_cast (show 2*γ+1≤2*γ+2 by omega)) g
  apply subGirth y
  intro a b u
  rw [← e]
  exact u.1

theorem wireBudget {k : ℕ} (hg : 0<γ) (hl : 2≤l) :
    2*γ+1≤γ*(2*l-1)^(k+1) := by
  have a := Nat.le_self_pow (by omega : k+1≠0) (2*l-1)
  exact le_trans (by omega : 2*γ+1 ≤ γ*3) (Nat.mul_le_mul_left _ (by omega))
end Tower
end
