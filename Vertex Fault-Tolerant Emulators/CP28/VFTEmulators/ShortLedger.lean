import VFTEmulators.FilterRisk
namespace VFTEmulators.FilterFan
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {G H K B : Graph V} {w : Weight V} {F : Finset V}
  {x y : V}

def bill (K : Graph V) (e : Sym2 V) :=
  record K 5 (projectEdge (fun x => (x,(0 : Fin 1))) e)
def paid (K B : Graph V) := B.biUnion (bill K)

theorem total_bill (K B : Graph V) : (paid K B).card ≤ 5 * B.card := by
  apply card_biUnion_le.trans
  simpa only [bill,sum_const,smul_eq_mul,mul_comm B.card] using
    sum_le_sum (s := B) (fun e _ => (record_size K 5 (projectEdge (fun x => (x,(0 : Fin 1))) e)).2)

theorem price (a : s(x,y) ∈ B) (c : dist K unitW ∅ x y < 6) :
    dist (paid K B) unitW ∅ x y ≤ dist K unitW ∅ x y := by
  obtain ⟨n,eq,p⟩ := attained (fun _ _ _ => unit_nat) (c.trans (by norm_num))
  rw [eq] at c ⊢
  have small : n < 6 := by exact_mod_cast c
  have sub : bill K s(x,y) ⊆ paid K B := fun _ h => mem_biUnion.mpr ⟨_,a,h⟩
  apply (antitone sub _ _ _ _).trans
  rw [bill,proj_pair]
  exact record_path (x := (x,(0 : Fin 1))) (y := (y,(0 : Fin 1))) (by omega) p

omit [DecidableEq V] in
theorem trim (retain : ∀ u v, u ∉ F → v ∉ F → Adj G u v → Adj K u v)
    (low : ∀ a b, Adj G a b → 1 ≤ w a b) :
    dist K unitW ∅ x y ≤ dist G w F x y := by
  apply le_dist
  intro c p
  induction p with
  | nil => simp [self _ _ (notMem_empty _)]
  | @cons a b c _ h e rest ih =>
    exact (tri K unitW ∅ a b c).trans (add_le_add
      ((edge unitW (notMem_empty _) (notMem_empty _) (retain a b h rest.start e)).trans
        (low a b e)) ih)

theorem pay_one (retain : ∀ u v, u ∉ F → v ∉ F → Adj G u v → Adj K u v)
    (low : ∀ a b, Adj G a b → 1 ≤ w a b)
    (prior : ∀ a b, a ∉ F → b ∉ F → Adj H a b →
      s(a,b) ∈ K.erase s(x,y) ∨ s(a,b) ∈ B)
    (far : 5 < dist (K.erase s(x,y)) unitW ∅ x y)
    (skip : cost G H w F x y ≤ 5) :
    s(x,y) ∈ paid K B := by
  by_contra miss
  let L := K.erase s(x,y)
  have sub : paid K B ⊆ L := by
    intro a ha
    obtain ⟨e,_,m⟩ := mem_biUnion.mp ha
    exact mem_erase.mpr ⟨fun eq => miss (eq ▸ ha),(record_size ..).1 m⟩
  have lower : min 6 (dist L unitW ∅ x y) ≤ cost G H w F x y := by
    apply le_dist
    suffices aux : ∀ i j a, Route H (dist G w F) F i j a → min 6 (dist L unitW ∅ i j) ≤ a from aux x y
    intro i j c p
    induction p with
    | nil => simp [self _ _ (notMem_empty _)]
    | @cons a b c val h e rest ih =>
      by_cases big : 6 ≤ dist G w F a b
      · exact min_le_of_left_le (big.trans le_self_add)
      by_cases tail : 6 ≤ val
      · exact min_le_of_left_le (tail.trans le_add_self)
      have step : dist L unitW ∅ a b ≤ dist G w F a b := by
        rcases prior a b h rest.start e with m|m
        · exact (edge unitW (notMem_empty _) (notMem_empty _) (G := L) ⟨e.1,m⟩).trans
            (positive low e.1)
        have q := trim (x := a) (y := b) retain low
        exact (antitone sub _ _ _ _).trans ((price m (q.trans_lt (lt_of_not_ge big))).trans q)
      have q := (min_le_iff.mp ih).resolve_left tail
      exact min_le_of_right_le ((tri L unitW ∅ a b c).trans (add_le_add step q))
  exact (not_le_of_gt (lt_min (by norm_num : (5:ℝ≥0∞) < 6) far)) (lower.trans skip)
end
end VFTEmulators.FilterFan
