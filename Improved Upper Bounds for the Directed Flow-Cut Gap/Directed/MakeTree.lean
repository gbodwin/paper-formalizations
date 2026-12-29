import Directed.MakeStep
namespace Directed.Maker
open Finset Adaptive Fair
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {P : Finset (Pair V)} {U : Finset V} {B L : ℚ} {w : Family V} {ρ : ℝ} {cmp : ℚ → ℚ → Bool}

def loop (G : V → V → Prop) [DecidableRel G] (cmp : ℚ → ℚ → Bool) :
    ℕ → Finset (Pair V) → Finset V → Family V → ℚ → Code (Finset V)
  | 0,_,U,_,_ => .emit U
  | n+1,P,U,w,B =>
    if live : P.Nonempty then
      let e := update G cmp P U w B
      draw G U e.1 P live (fun j Y => loop G cmp n (P.erase j.val) (U \ Y) e.1 e.2)
    else .emit U

theorem loop_spec (test : Test cmp ρ) (v : OK G P U (real w) B) (hb : (0:ℝ) ≤ B)
    {n : ℕ} (hn : P.card = n) :
    ∃ p, Run G ρ P U (real w) B p ∧ Printed G ρ P U (real w) B p ∧
      Matches (loop G cmp n P U w B) p (n*Fair.budget (Fintype.card V)) := by
  induction n generalizing P U w B with
  | zero =>
    have h := card_eq_zero.mp hn
    subst P
    refine ⟨_,.done,.done,⟨trivial,Nat.zero_le _,fun F => ?_⟩⟩
    rw [Law.pure_mean]; rfl
  | succ n ih =>
    have live := card_pos.mp (show 0 < P.card by omega)
    let e := update G cmp P U w B
    have pick : Update G ρ P U (real w) B (real e.1) e.2 := update_spec test v hb
    obtain ⟨v',b'⟩ := pick.valid v hb
    have small (j : ↥P) : (P.erase j.val).card = n := by rw [card_erase_of_mem j.property,hn]; omega
    choose q run ep h using fun (j : ↥P) (Y : Finset V) =>
      ih (v'.shrink (erase_subset _ _) (sdiff_subset (t:=Y))) b' (small j)
    rw [loop,dite_eq_left live,Nat.succ_mul,add_comm]
    exact step_law v' live pick run ep h

def initial (G : V → V → Prop) [DecidableRel G] (L : ℚ) :=
  univ.filter fun p : Pair V => 1 ≤ Program.metric G (fun _ => 1/L) p.1 p.2

def tree (G : V → V → Prop) [DecidableRel G] (cmp : ℚ → ℚ → Bool) (L : ℚ) :=
  let P := initial G L
  loop G cmp P.card P univ (fun _ _ => 1/L) (1/L)

theorem initial_eq (G : V → V → Prop) [DecidableRel G] (hl : 0 < L) :
    initial G L = P0 G (L:ℝ) := by
  have he : lift (fun _ : V => (1:ℚ)/L) = fun _ => (1:ℝ)/L := by funext; simp [lift]
  have nn : ∀ x, 0 ≤ lift (fun _ : V => (1:ℚ)/L) x := by rw [he]; intro; positivity
  ext j
  simp only [initial,P0,mem_filter,← he,metric_cast nn]
  norm_cast

theorem tree_spec (G : V → V → Prop) [DecidableRel G] (test : Test cmp ρ) (hl : 0 < L) :
    ∃ p, Original G (L:ℝ) ρ p ∧ Printed G ρ (P0 G (L:ℝ)) univ (w0 (L:ℝ)) (1/(L:ℝ)) p ∧
      Matches (tree G cmp L) p (Fintype.card V^2 * Fair.budget (Fintype.card V)) := by
  have he : real (fun _ _ : _ => (1:ℚ)/L : Family V) = w0 (L:ℝ) := by
    funext j x; simp [real,lift,w0]
  have h : (((1:ℚ)/L:ℚ):ℝ) = 1/(L:ℝ) := by simp
  have v : OK G (initial G L) univ (real (fun _ _ => (1:ℚ)/L)) (((1:ℚ)/L:ℚ):ℝ) := by
    rw [he,h,initial_eq G hl]
    exact Adaptive.start (by positivity)
  obtain ⟨p,r,e,c⟩ := loop_spec test v (by positivity) rfl
  rw [he,h,initial_eq G hl] at r e
  exact ⟨p,r,e,⟨c.ok,c.depth.trans (Nat.mul_le_mul_right _ (card_bound _)),c.same⟩⟩
end Directed.Maker
