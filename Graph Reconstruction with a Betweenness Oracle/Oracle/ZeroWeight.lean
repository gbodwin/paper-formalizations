import Oracle.WeightedPaths
namespace Oracle.ZeroWeight
open SimpleGraph Finset
noncomputable section
abbrev Z := Bool × Bool
def side (d : Bool) (x : Z) := if d then x.1 else x.2
def alt (d : Bool) (x : Z) : Z := if d then (x.1,!x.2) else (!x.1,x.2)
def other (x : Z) : Z := (!x.1,!x.2)
def cycle (d : Bool) : SimpleGraph Z where
  Adj x y := side d x ≠ side d y
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => fun h => h rfl⟩

/-- With every edge assigned zero, every simple path is shortest. -/
def ans (G : SimpleGraph Z) (x m y : Z) :=
  ∃ p : G.Walk x y, p.IsPath ∧ m ∈ p.support

theorem cycle_bits (d : Bool) (x m y : Z) :
    ans (cycle d) x m y ↔ x ≠ y ∨ m = x := by
  by_cases e : x = y
  · subst y
    constructor
    · rintro ⟨p,h,a⟩
      have := Walk.isPath_iff_nil.mp h
      cases this
      exact .inr (by simpa using a)
    · rintro (h|rfl)
      · exact (h rfl).elim
      · exact ⟨.nil,.nil,by simp⟩
  refine iff_of_true ?_ (.inl e)
  by_cases same : side d x = side d y
  · let a := if side d x = side d m then other x else m
    have h : side d x ≠ side d a ∧ m ∈ [x,a,y] := by
      have fact : ∀ (i : Bool) (u v w : Z), u ≠ w → side i u = side i w →
          let z := if side i u = side i v then other u else v
          side i u ≠ side i z ∧ v ∈ [u,z,w] := by decide
      exact fact d x m y e same
    have f : (cycle d).Adj x a := h.1
    have g : (cycle d).Adj a y := (same ▸ h.1 : side d y ≠ side d a).symm
    exact ⟨.cons f (.cons g .nil),Walk.IsPath.mk' (by simp [f.ne,g.ne,e]),h.2⟩
  · have fact : ∀ (i : Bool) (u v w : Z), side i u ≠ side i w →
        let a := alt i w
        let b := alt i u
        side i u ≠ side i a ∧ side i a ≠ side i b ∧ side i b ≠ side i w ∧
          [u,a,b,w].Nodup ∧ v ∈ [u,a,b,w] := by decide
    obtain ⟨f,g,h,n,w⟩ := fact d x m y same
    exact ⟨.cons f (.cons g (.cons h .nil)),Walk.IsPath.mk' n,w⟩

theorem connected (d : Bool) : (cycle d).Connected := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨p,_⟩ := (cycle_bits d a a b).mpr (.inr rfl)
  exact p.reachable

def parity (x : Z) := xor x.1 x.2

theorem no_common (T : SimpleGraph Z) (h : T ≤ cycle false) (k : T ≤ cycle true) :
    ¬T.Connected := by
  have step : ∀ a b : Z, side false a ≠ side false b → side true a ≠ side true b →
      parity a = parity b := by decide
  have path {a b} (p : T.Walk a b) : parity a = parity b := by
    induction p with
    | nil => rfl
    | cons e _ ih => exact (step _ _ (h e) (k e)).trans ih
  intro c
  obtain ⟨p⟩ := c (false,false) (false,true)
  exact (by decide : parity (false,false) ≠ parity (false,true)) (path p)

theorem obstruction :
    (cycle false).Connected ∧ (cycle true).Connected ∧ ans (cycle false) = ans (cycle true) ∧
    ¬ ∃ T : SimpleGraph Z, T.Connected ∧ T ≤ cycle false ∧ T ≤ cycle true := by
  refine ⟨connected _,connected _,?_,?_⟩
  · funext a b c
    rw [propext (cycle_bits false a b c),propext (cycle_bits true a b c)]
  · rintro ⟨T,c,h,k⟩
    exact no_common T h k c
end
end Oracle.ZeroWeight
