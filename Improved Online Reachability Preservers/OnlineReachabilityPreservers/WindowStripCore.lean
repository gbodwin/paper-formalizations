import OnlineReachabilityPreservers.WindowStripGains
import OnlineReachabilityPreservers.WindowStripBoundary

/-! In the concrete strip, the full exclusion bound holds before
attaching the terminal vertices. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Layout
open scoped Classical
variable {N d : ℕ} [NeZero d] [Nontrivial (ZMod d)]

def blank (N d : ℕ) : Cut (Dim N) 64 d :=
  ⟨⟨0,by unfold Dim;omega⟩,fun _ => 0,fun _ _ => rfl⟩

omit [NeZero d] [Nontrivial (ZMod d)] in
theorem blank_side (k : ℕ) (g : Copy N d) : (blank N d).side k g = 0 := by
  unfold Cut.side
  split <;> rfl

def test : Row N d → Bool → Cut (Dim N) 64 d
  | .inl _,_ => blank N d
  | .inr e,b => cutAt e b

def location : Row N d → Bool → Vtx N d → ℕ
  | .inl _,_,x => (node x.1).hi.val
  | .inr e,_,x => pos e.1 x.1

def toll : Row N d → Bool → Row N d → Vtx N d → Vtx N d → ℤ
  | .inl _,_,_,_,_ => 0
  | .inr e,b,i,x,y => fee e b i x y

omit [NeZero d] in
theorem natural_pos (k : Place N) : (node k).AtLevel (node k).hi.val := by
  simp only [Band.AtLevel,node,Touch]
  omega

theorem pay (a : Row N d) (b : Bool) (i : Row N d) (x y : Vtx N d)
    (step : Step i x y) : (test a b).Cross (location a b) rep x y (toll a b i x y) := by
  cases a with
  | inr e => exact crossing e b i x y step
  | inl w =>
    cases step with
    | main g l r lt =>
      apply Cut.straight ((node _).pay (natural_pos _) _ g) ((node _).pay (natural_pos _) _ g)
      simp [toll,test,blank_side]
    | aux e s t g h l r lt =>
      have eq := line_same.mp (l.trans r.symm)
      apply Cut.across ((node _).pay (natural_pos _) _ g) ((node _).pay (natural_pos _) _ h)
        ((arm _).through (atArm _) _ eq)
      simp [toll,test,blank_side]

theorem two_costs (a r i j : Row N d) (x y u v w z : Vtx N d)
    (sr : Step r x y) (si : Step i u v) (sj : Step j w z)
    (hi : 0 < cost a i u v) (hj : 0 < cost a j w z) :
    cost a r x y < cost a i u v + cost a j w z := by
  by_cases h : 0 < cost a r x y
  · obtain ⟨_,_,_,_,_,_,eq⟩ := positive sr h
    obtain ⟨_,_,_,_,_,_,eq'⟩ := positive si hi
    obtain ⟨_,_,_,_,_,_,eq''⟩ := positive sj hj
    rw [eq,eq',eq'']
    exact gap_two ..
  omega

def layout (N d : ℕ) [NeZero d] [Nontrivial (ZMod d)] :
    Skeleton (Dim N) 64 d (@Step N d _ _) where
  aux := aux
  right := right
  rep := rep
  cut := test
  loc := location
  toll := toll
  cost := cost
  split a i x y _ := by
    cases a with
    | inl => rfl
    | inr e => exact split_cost e i x y
  cross := pay
  off a i x y _ ne := by
    cases a with
    | inl => exact le_rfl
    | inr e =>
      cases i with
      | inl =>
        simp only [cost,costAt]
        split
        · exact (gap_pos ..).le
        exact le_rfl
      | inr f =>
        have h : f ≠ e := fun k => ne (congrArg Sum.inr k.symm)
        simp [cost,costAt,h]
  neg i x y st ha := by
    cases st with
    | main => exact False.elim ha
    | aux e s t g h l r lt => simpa [cost,costAt] using sub_neg.mpr lt
  roles a i x y step p := by
    obtain ⟨_,_,rfl,rfl,_⟩ := positive step p
    exact ⟨trivial,fun h => h⟩
  same _ _ _ _ _ _ _ := determines
  two := two_costs
  partner _ _ _ _ := paired_hit
  covered _ _ _ := some_hit

theorem bridgeFree (N d : ℕ) [NeZero d] [Nontrivial (ZMod d)] :
    BridgeFree (@Step N d _ _) 6 :=
  (layout N d).free (by decide)

end OnlineReachabilityPreservers.WindowStrip.Layout
