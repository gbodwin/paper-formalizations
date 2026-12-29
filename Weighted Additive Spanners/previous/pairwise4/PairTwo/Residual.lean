import PairTwo.Patch
open Finset
namespace WA.Exec.Pair
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
    {x y z : V} {Z : Finset V} {a : ℝ} {i k : ℕ}

def request (N : Network V) (F : Ed V) (x y : V) : Option (Route V) :=
  match shortest N N.E x y with
  | none => none
  | some r =>
    match shortest N F x y with
    | none => some r
    | some p => if p.cost ≤ r.cost + 2*N.peak then none else some r

def Justified (N : Network V) (F : Ed V) (x y : V) (r : Route V) : Prop :=
  ¬ Can N.real F x y (dist N.real x y + 2*N.real.W) ∧
  (r.cost:ℝ) = dist N.real x y ∧
  ∃ i Z, Path N.real F x y (dist N.real x y) i r.edges Z

theorem decision (sub : F ⊆ N.E) (x y : V) :
    (request N F x y = none ∧ OK N.real F (2*N.real.W) (x,y)) ∨
    ∃ r, request N F x y = some r ∧ Justified N F x y r := by
  unfold request
  cases e : shortest N N.E x y with
  | none =>
    exact .inl ⟨rfl,fun h => ((unreachable (Subset.refl _) |>.mp e) h).elim⟩
  | some r =>
    obtain ⟨cost,path⟩ := original e
    cases h : shortest N F x y with
    | none =>
      refine .inr ⟨r,rfl,?_,cost,path F⟩
      exact fun p => (unreachable sub |>.mp h) ⟨_,p⟩
    | some p =>
      have iff : Can N.real F x y (dist N.real x y + 2*N.real.W) ↔
          p.cost ≤ r.cost + 2*N.peak := by
        rw [(exactDistance sub h).2,← cost,show N.real.W = (N.peak:ℝ) from rfl]
        exact_mod_cast (show p.cost ≤ r.cost + 2 * N.peak ↔ p.cost ≤ r.cost + 2 * N.peak from Iff.rfl)
      by_cases le : p.cost ≤ r.cost + 2*N.peak
      · exact .inl ⟨by simp [le],fun _ => iff.mpr le⟩
      exact .inr ⟨r,by simp [le],mt iff.mp le,cost,path F⟩

omit [LinearOrder V] [Fintype V] in
theorem Justified.forces {r : Route V} (h : Justified N F x y r) :
    Reach N.real x y ∧ ¬ OK N.real F (2*N.real.W) (x,y) := by
  obtain ⟨_,_,q⟩ := h.2.2
  have reach : Reach N.real x y := ⟨_,q.use q.sub⟩
  exact ⟨reach,fun ok => h.1 (ok reach)⟩

theorem skip_iff (sub : F ⊆ N.E) :
    request N F x y = none ↔ OK N.real F (2*N.real.W) (x,y) := by
  rcases decision sub x y with ⟨h,ok⟩|⟨r,h,proof⟩
  · exact iff_of_true h ok
  exact iff_of_false (by simp [h]) proof.forces.2



def remaining (N : Network V) (P : Finset (V × V)) (H : Ed V) :=
  P.filter fun p => (request N H p.1 p.2).isSome

variable {P : Finset (V × V)} {p : V × V} {H : Ed V}

theorem remain_iff (sub : H ⊆ N.E) :
    p ∈ remaining N P H ↔ p ∈ P ∧ ¬OK N.real H (2*N.real.W) p := by
  rcases p with ⟨x,y⟩
  simp [remaining,← skip_iff sub]
  cases request N H x y <;> simp

theorem remain_eq (sub : H ⊆ N.E) :
    remaining N P H = leftOver N.real P H (2*N.real.W) := by
  ext p
  rw [remain_iff sub]
  simp [leftOver]

theorem remain_mono {A B : Ed V} (inc : A ⊆ B) (sub : B ⊆ N.E) :
    remaining N P B ⊆ remaining N P A := by
  intro p hp
  obtain ⟨mem,bad⟩ := (remain_iff sub).mp hp
  exact (remain_iff (inc.trans sub)).mpr ⟨mem,fun ok => bad (ok.mono inc le_rfl)⟩

theorem missed {q : ℕ} (hq : 0 < q) (hp : #P ≤ q^3) {R : Finset V}
    (bad : p ∈ remaining N P (trial N P q R)) :
    p ∈ P ∧ Fintype.card V ≤ 3*q*#(targets N q p) ∧ Disjoint R (targets N q p) := by
  obtain ⟨sb,_,buy⟩ := base_spec N hp
  have sub : trial N P q R ⊆ N.E := union_subset sb (Two.forest_spec N R).1
  obtain ⟨mem,h⟩ := (remain_iff sub).mp bad
  have reach : Reach N.real p.1 p.2 := Classical.byContradiction (fun no => h (fun he => (no he).elim))
  have long : ¬ Ready N.real (initial N q) (Fintype.card V/q^2) p := by
    intro r
    exact h (fun _ => ((buy p mem r).mono subset_union_left).weaken (by linarith [N.real.nonneg]))
  obtain ⟨cnt,hit⟩ := long_spec hq reach long
  exact ⟨mem,cnt,Classical.byContradiction (fun no => h ((hit R no).mono subset_union_right le_rfl))⟩

end WA.Exec.Pair
