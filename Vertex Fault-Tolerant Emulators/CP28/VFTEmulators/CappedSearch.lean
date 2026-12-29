import VFTEmulators.DistanceCap
namespace VFTEmulators.Finder
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {G H : Graph V} {F A : Finset V}
    {x y : V} {f k t : ℕ}
local notation "N" => Fintype.card V

/-- Capping the test horizon preserves all shortest-route support choices. -/
theorem supports (t : ℕ) : shortest G H x y F (min t (N*N)) A ↔ shortest G H x y F t A := by
  constructor
  · rintro ⟨j,h,l,ok⟩
    exact ⟨j,h,le_trans l (min_le_left ..),ok⟩
  rintro ⟨j,h,l,ok⟩
  have a := cost_cap (G := G) (H := H) (F := F) (x := x) (y := y)
    (h.trans_lt (ENNReal.natCast_lt_top _))
  rw [h] at a
  exact ⟨j,h,le_min l (by exact_mod_cast a),ok⟩

def capped (G H : Graph V) (x y : V) (k f : ℕ) : Bool × ℕ :=
  if x ≠ y ∧ s(x,y) ∈ H then (false,1)
  else
    let r := loop G H x y (min (2*k-1) (N*N)) (N+1) ∅
    (decide (r.1.card ≤ (2*k-2)*f),r.2+6)

def workPoly (n : ℕ) := (n+1)*(queryBound n (n*n)+2)+7

theorem time (G H : Graph V) (x y : V) (k f : ℕ) :
    (capped G H x y k f).2 ≤ workPoly N := by
  unfold capped workPoly
  split
  · simp only;omega
  let u := min (2*k-1) (N*N)
  have le : u ≤ N*N := min_le_right ..
  have qb : queryBound N u ≤ queryBound N (N*N) := by
    unfold queryBound oneLayer hopBound lengthBound
    gcongr
  have h := (loop_bound G H x y u (N+1) ∅).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left (N+1) (Nat.add_le_add_right qb 2)) 1)
  dsimp only [u] at h
  dsimp only
  omega

theorem no (hxy : x ≠ y)
    (close : ∀ F : Finset V, F.card ≤ (2*k-2)*f → x ∉ F → y ∉ F →
      cost G H unitW F x y ≤ (↑(2*k-1 : ℕ))) :
    (capped G H x y k f).1 = false := by
  unfold capped
  split
  · rfl
  rename_i he
  have d := terminal (G := G) (F := ∅) (t := min (2*k-1) (N*N)) hxy he (N+1)
    (by simp) (by simp) (by simp)
  exact decide_eq_false (fun h => d.2.2 ((truncate _).mpr (close _ h d.1 d.2.1)))

theorem yes (g : Adj G x y) (hk : 1 ≤ k) (ha : A.card ≤ f)
    (hx : x ∉ A) (hy : y ∉ A) (long : ¬cost G H unitW A x y ≤ (↑(2*k-1 : ℕ))) :
    (capped G H x y k f).1 = true := by
  unfold capped
  split
  · rename_i e
    have h : 1 ≤ 2*k-1 := by omega
    have h1 : cost G H unitW A x y ≤ 1 :=
      (edge _ hx hy e).trans (edge unitW hx hy g)
    exact False.elim (long (h1.trans (by exact_mod_cast h)))
  rename_i he
  apply decide_eq_true
  have h := quota (F := ∅) g.1 he (N+1) hx hy (mt (truncate _).mp long)
  rw [card_empty,zero_add,sdiff_empty] at h
  exact h.trans (Nat.mul_le_mul (by omega) ha)
end
end VFTEmulators.Finder
