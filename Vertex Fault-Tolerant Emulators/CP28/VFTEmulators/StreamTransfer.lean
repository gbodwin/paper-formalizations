import VFTEmulators.GroupLaw
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d k Q : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (hq : 0 < Q)
  {r : Rule k Q} {ε : ℚ}

def groups (n k : ℕ) := n*n*(n*n*k)
local notation "N" => Fintype.card V

omit [Fintype V] [DecidableEq V] in
theorem groupNum (W : Type) [Fintype W] [DecidableEq W] (t : ℕ) :
    Fintype.card (Group W t) ≤ groups (Fintype.card W) t := by
  have sym : Fintype.card (Sym2 W) ≤ Fintype.card W * Fintype.card W := by
    simpa using Dual.graph_order (univ : Graph W)
  simp only [Group,Fintype.card_prod,Fintype.card_fin,groups]
  exact Nat.mul_le_mul_right _ sym

include hd hq
theorem transfer (hr : Approx N d r ε) (nonneg : 0 ≤ ε) (bad : Graph V → Prop) :
    avg (fun z : Seed V k Q => ind (bad (scan X f (quick b r z)))) ≤
    avg (fun t : Length.Tape V d k => ind (bad (scan X f (raw b t)))) + (groups N k:ℚ)*ε := by
  let : NeZero Q := ⟨hq.ne'⟩
  let : Nonempty (Length.Tape V d k) := ⟨fun _ _ => ⟨0,pow_pos hd _⟩⟩
  let cost := fun (U : Finset (Group V k)) (p : Space V d k Q) =>
    ind (bad (scan X f (mix b r U p)))
  have bound (U : Finset (Group V k)) :
      avg (cost U) ≤ avg (cost ∅) + (U.card:ℚ)*ε := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert g U new ih =>
      have exchange (S : Finset (Group V k)) :=
        resample (cost S) (splice g) (fun x y => splice g y x)
          (by intro z;exact Prod.ext (undo ..) (undo ..))
      have localBound : avg (cost (insert g U)) ≤ avg (cost U) + ε := by
        rw [← exchange (insert g U),← exchange U]
        refine (average_le (fun p => substitute g b X f hd hq hr U new p bad)).trans ?_
        have e := average_linear
          (fun p : Space V d k Q => avg (fun q => cost U (splice g p q))) ε 1
        simpa only [one_mul,add_comm,cost] using e.le
      rw [card_insert_of_notMem new,Nat.cast_add,Nat.cast_one]
      linarith
  have aux := (bound univ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show (((univ : Finset (Group V k)).card):ℚ) ≤ groups N k by
      rw [card_univ];exact_mod_cast groupNum V k) nonneg))
  rw [← average_snd (I := Length.Tape V d k),← average_prod (J := Seed V k Q)
    (fun t : Length.Tape V d k => ind (bad (scan X f (raw b t))))]
  have all (p : Space V d k Q) : mix b r univ p = quick b r p.2 := by funext u h;simp [mix]
  have none (p : Space V d k Q) : mix b r ∅ p = raw b p.1 := by funext u h;simp [mix]
  simpa only [cost,all,none] using aux
end
end VFTEmulators.Stream
