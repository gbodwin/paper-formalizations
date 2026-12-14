import OnlineReachabilityPreservers.RaffleBands

/-! Pay for removing a whole gap class and for arbitrary erasures.
The remaining unmarked short returns stay inside their length bands
whenever touching paths have close original lengths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M : ℕ} {I Ω T : Type*} [LinearOrder I] [Fintype I]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List (Fin n)}
  {j : T → I} {x y : T → Fin n}

variable (d : I → ℕ) (s : Fin 32)

noncomputable def strip (rows : I → List (Fin n)) (i : I) :=
  if gap (d i) = s then [] else rows i

omit [LinearOrder I] [Fintype I] in
theorem part (rows : I → List (Fin n)) (i : I) : (strip d s rows i).Sublist (rows i) := by
  unfold strip
  split <;> simp

def Near (d : I → ℕ) (rows : I → List (Fin n)) (j : T → I) (x y : T → Fin n) (k : ℕ) :=
  ∀ ⦃i l⦄, Contact rows j x y k i l → 50*d i ≤ 51*d l ∧ 50*d l ≤ 51*d i

omit [LinearOrder I] in
theorem same (ss : ∀ i, (rows i).Nodup) (positive : ∀ i, 0 < d i)
    (good : Near d rows j x y k) {i l}
    (touch : Contact (strip d s rows) j x y k i l) : top d s i = top d s l := by
  have lift {r a b} (h : Before (strip d s rows) r a b) :=
    listBefore_of_sublist (ss r) (part d s rows r) h
  have live {r a b} (h : Before (strip d s rows) r a b) : gap (d r) ≠ s := by
    intro eq
    have on := h.1
    simp [strip,eq] at on
  have carry {a b : Fin n} (h : Edge (graph (strip d s rows) j x y) a b) :
      Edge (graph rows j x y) a b := by
    classical
    obtain ⟨r,h,off⟩ := (mem_filter.mp h).2
    exact edge (i := r) ⟨lift h,off⟩
  obtain ⟨a,b,v,w,f,g,ab,pre,vw,post,len⟩ := touch
  obtain ⟨left,right⟩ := good (i := i) (l := l) ⟨a,b,v,w,f,g,lift ab,
    project_reachIn id (fun {_ _} => carry) f pre,⟨lift vw.1,vw.2⟩,
    project_reachIn id (fun {_ _} => carry) g post,len⟩
  unfold top
  rw [agree (positive i) (positive l) (live ab) (live vw.1) left right]

def missing (d : I → ℕ) (L : ℕ) (rows : I → List (Fin n)) :=
  ∑ i, (d i-L-(rows i).length)

omit [LinearOrder I] in
theorem remaining {L : ℕ} (pl : 0 < L) (positive : ∀ i, 0 < d i)
    (low : 32*(∑ i, if gap (d i) = s then d i-L else 0) ≤ ∑ i, (d i-L))
    (rows : I → List (Fin n)) :
    31*(∑ i, (d i-L)) ≤ 32*(capacity (strip d s rows) (fun i => top d s i/L) L +
      missing d L rows) := by
  have enough (i) : d i-L ≤
      min (top d s i/L*L) (strip d s rows i).length + (d i-L-(rows i).length) +
      (if gap (d i) = s then d i-L else 0) := by
    have room := (fit d s i (positive i)).1
    have high := Nat.lt_mul_div_succ (top d s i) pl
    rw [mul_add,mul_one,mul_comm L] at high
    unfold strip
    split <;> omega
  have pay := sum_le_sum (s := univ) fun i _ => enough i
  rw [sum_add_distrib,sum_add_distrib] at pay
  dsimp only [capacity,missing]
  omega

end OnlineReachabilityPreservers.Raffle
