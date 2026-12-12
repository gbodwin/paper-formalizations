import OnlineReachabilityPreservers.LiftedBoxRows
import OnlineReachabilityPreservers.IncidenceFullThree

/-! The bounded-mean construction excludes incidence triangles even
before ordering the rows. This allows an exact exchange of budgets. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.DualBox
open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {w d q B : ℕ} {s : Fin d → ℕ}

def hit (s : Fin d → ℕ) (a : Fin d × ZMod q) (x : Fin w × ZMod q) : Prop :=
  x.2 = a.2 + (x.1.val : ZMod q) * s a.1

private theorem separate {a : Fin d × ZMod q} {x y : Fin w × ZMod q}
    (xy : x ≠ y) (ax : hit s a x) (ay : hit s a y) :
    x.1.val < y.1.val ∨ y.1.val < x.1.val := by
  refine lt_or_gt_of_ne fun eq => xy (Prod.ext (Fin.ext eq) ?_)
  unfold hit at ax ay
  rw [ax,ay,eq]

private theorem one {a b : Fin d × ZMod q} {x : Fin w × ZMod q}
    (ax : hit s a x) (bx : hit s b x) (eq : a.1 = b.1) : a = b := by
  unfold hit at ax bx
  rw [eq] at ax
  exact Prod.ext eq (add_right_cancel (ax.symm.trans bx))

private theorem diff {a : Fin d × ZMod q} {x y : Fin w × ZMod q}
    (xy : x.1.val < y.1.val) (ax : hit s a x) (ay : hit s a y) :
    (((y.1.val-x.1.val)*s a.1 : ℕ) : ZMod q) = y.2 - x.2 := by
  unfold hit at ax ay
  rw [Nat.cast_mul,Nat.cast_sub xy.le,ay,ax]
  ring

theorem unique [NeZero q] (inj : Function.Injective s) (fit : ∀ i, s i ≤ B)
    (room : (w-1)*B < q) : IncidencePairUnique (hit (w := w) (q := q) s) := by
  have ordered {a b : Fin d × ZMod q} {x y : Fin w × ZMod q}
      (xy : x.1.val < y.1.val) (ax : hit s a x) (ay : hit s a y)
      (bx : hit s b x) (by' : hit s b y) : a = b := by
    have small (i) : (y.1.val-x.1.val)*s i < q :=
      (Nat.mul_le_mul (by omega) (fit i)).trans_lt room
    have eq := congrArg ZMod.val ((diff xy ax ay).trans (diff xy bx by').symm)
    rw [ZMod.val_natCast_of_lt (small _), ZMod.val_natCast_of_lt (small _)] at eq
    exact one ax bx (inj (Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt xy) eq))
  intro a b x y xy ax ay bx by'
  rcases separate xy ax ay with h|h
  · exact ordered h ax ay bx by'
  exact ordered h ay ax by' bx

theorem no_triangle [NeZero q] (fit : ∀ i, s i ≤ B) (room : (w-1)*B < q)
    (sep : BoundedMeanSeparatingSlopes (w-1) s) :
    IncidenceNoTriangle (hit (w := w) (q := q) s) := by
  have stop {a b r : Fin d × ZMod q} {x y z : Fin w × ZMod q}
      (ra : r ≠ a) (xy : x.1.val < y.1.val) (yz : y.1.val < z.1.val)
      (ax : hit s a x) (ay : hit s a y) (by' : hit s b y)
      (bz : hit s b z) (rx : hit s r x) (rz : hit s r z) : False := by
    let u := y.1.val - x.1.val
    let v := z.1.val - y.1.val
    have sum : u+v = z.1.val-x.1.val := by unfold u v; omega
    have le : u+v ≤ w-1 := by omega
    have lo : u*s a.1 + v*s b.1 < q := by
      refine (Nat.add_le_add (Nat.mul_le_mul_left u (fit _)) (Nat.mul_le_mul_left v (fit _))).trans_lt ?_
      rw [← add_mul]
      exact (Nat.mul_le_mul_right _ le).trans_lt room
    have hi : (u+v)*s r.1 < q := (Nat.mul_le_mul le (fit _)).trans_lt room
    have eq : ((u*s a.1 + v*s b.1 : ℕ) : ZMod q) = (((u+v)*s r.1 : ℕ) : ZMod q) := by
      rw [Nat.cast_add,sum,diff (xy.trans yz) rx rz]
      unfold u v
      rw [diff xy ax ay,diff yz by' bz]
      ring
    have lift := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt lo,ZMod.val_natCast_of_lt hi] at lift
    apply ra
    apply one rx ax
    symm
    apply sep ![u,v] ![a.1,b.1] r.1 _ _ 0
    · exact Nat.sub_pos_of_lt xy
    · simpa [Fin.sum_univ_two] using le
    · simpa [Fin.sum_univ_two] using lift
  intro a b r x y z ab ra rb xy yz xz ax ay by' bz rx rz
  rcases separate xy ax ay with f|f <;> rcases separate yz by' bz with g|g
  · exact stop ra f g ax ay by' bz rx rz
  · rcases separate xz rx rz with h|h
    · exact stop ra.symm h g rx rz bz by' ax ay
    exact stop rb.symm h f rz rx ax ay bz by'
  · rcases separate xz rx rz with h|h
    · exact stop ab.symm f h ay ax rx rz by' bz
    exact stop ab g h by' bz rz rx ay ax
  exact stop rb g f bz by' ay ax rz rx

private theorem graph_size {d q : ℕ} [NeZero q] (f : Fin d → ZMod q) :
    (univ.filter (fun x : Fin d × ZMod q => x.2 = f x.1)).card = d := by
  let pair (i : Fin d) := (i,f i)
  have eq : univ.filter (fun x : Fin d × ZMod q => x.2 = f x.1) = univ.image pair := by
    ext ⟨i,z⟩
    simp [pair,eq_comm]
  rw [eq,card_image_of_injective _ (fun i j e => congrArg Prod.fst e : Function.Injective pair)]
  simp

/-- A row for each layer and residue, with one line of each slope. -/
theorem rows {w d h a q : ℕ} (long : 2 ≤ w) (many : 2 ≤ d) (enough : d ≤ (a+1)^h)
    (space : liftedBoxModulus w h a ≤ q) :
    ∃ rows : Fin (w*q) → List (Fin (d*q)), Function.Injective rows ∧
      (∀ i, (rows i).Nodup ∧ (rows i).length = d) ∧ BridgeFree (Before rows) 3 ∧
      (∑ i, (rows i).length) = w*q*d ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = w) ∧
      listOutputAverageCaps rows := by
  classical
  obtain ⟨s,B,inj,fit,room,sep⟩ := lifted_box_slope_data long enough space
  have : NeZero q := ⟨by omega⟩
  let R := hit (w := w) (q := q) s
  have right (i : Fin w × ZMod q) : (univ.filter (fun a => R a i)).card = d := by
    convert graph_size (q := q) (d := d) (fun j => i.2 - (i.1.val : ZMod q)*(s j : ZMod q)) using 2
    ext a
    simp only [R, hit, mem_filter, mem_univ,true_and,eq_sub_iff_add_eq,eq_comm]
  have left (a : Fin d × ZMod q) : (univ.filter (R a)).card = w := by
    convert graph_size (q := q) (d := w) (fun x : Fin w => a.2 + (x.val : ZMod q)*(s a.1 : ZMod q)) using 2
    ext x
    simp [R,hit]
  exact fullThreeRows_of_finiteIncidence (fun i j => R j i)
    (IncidencePairUnique.swap (hit := R) (unique inj fit room))
    (IncidenceNoTriangle.swap (hit := R) (no_triangle fit room sep))
    (by simp [ZMod.card]) (by simp [ZMod.card]) right left many

end OnlineReachabilityPreservers.DualBox
