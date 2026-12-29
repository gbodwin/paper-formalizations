import MLWAS
import Failure
import Flow
import Coin
open MLWAS Finset
open scoped Classical

/- Independent interface checks. No preliminary shortest-path witnesses,
   cluster choices, good samples or optimizer data are inputs here. -/
variable {V : Type} [Fintype V] (G : Graph V)

theorem Scope.expandedSubset (S : Finset V) :
    ∃ H ⊆ G.E, (∀ x ∈ S, ∀ y ∈ S,
      distance G H x y ≤ distance G G.E x y + ↑(2*G.W)) ∧
      (H.card:ℝ) ≤ 24*Fintype.card V*G.W*Real.sqrt S.card := by
  obtain ⟨⟨h,c⟩,b⟩ := subsetwise G S
  exact ⟨_,h,fun x hx y hy => distance_iff.mp (c x hx y hy),b⟩

theorem Scope.expandedPairs (P : Finset (V × V)) :
    ∃ H ⊆ G.E, (∀ x y, (x,y) ∈ P →
      distance G H x y ≤ distance G G.E x y + ↑(6*G.W)) ∧
      (H.card:ℝ) ≤ 150*Fintype.card V*G.W*Real.sqrt (Real.sqrt P.card) := by
  obtain ⟨H,h,c,b⟩ := corollary_two G P
  exact ⟨H,h,fun x y e => distance_iff.mp (c (x,y) e),b⟩

theorem Scope.expandedHybrid {S : ℕ → Finset V} (nested : Antitone S) (L : ℕ)
    (hw : 1 ≤ G.W) (hs : 0 < (S 0).card) :
    ∃ H : ℕ → Edges V, (∀ i < L, H i ⊆ G.E ∧ ∀ x ∈ S i, ∀ y ∈ S i,
      distance G (H i) x y ≤ distance G G.E x y + ↑(2*G.W)) ∧
      (∀ i j, i ≤ j → j < L → H j ⊆ H i) ∧
      ∀ R : ℕ → Edges V, (∀ i < L, R i ⊆ G.E ∧ ∀ x ∈ S i, ∀ y ∈ S i,
        distance G (R i) x y ≤ distance G G.E x y + ↑(2*G.W)) →
        (∀ i j, i ≤ j → j < L → R j ⊆ R i) →
        (↑(∑ i ∈ range L, (H i).card):ℝ) ≤
          (4*(96*Fintype.card V*G.W/Real.sqrt (S 0).card)) *
          ↑(∑ i ∈ range L, (R i).card) := by
  let P := network G (2*G.W) S nested
  obtain ⟨e,ex⟩ := exact_exists P
  have full : Feasible P L (fun _ => G.E) :=
    ⟨fun i _ => ⟨Subset.rfl,P.full i⟩,fun _ _ _ _ => Subset.rfl⟩
  have a := (theorem_five_fallback nested hw hs ex full).1
  refine ⟨rounding L (hybrid G S e),?_,a.2,?_⟩
  · intro i hi
    exact ⟨(a.1 i hi).1,fun x hx y hy => distance_iff.mp ((a.1 i hi).2 x hx y hy)⟩
  · intro R cover mono
    have feasible : Feasible P L R := ⟨fun i hi => ⟨(cover i hi).1,
      fun x hx y hy => distance_iff.mpr ((cover i hi).2 x hx y hy)⟩,mono⟩
    exact (theorem_five_fallback nested hw hs ex feasible).2

theorem Scope.expandedUnit {S : ℕ → Finset V} (nested : Antitone S) (L : ℕ) (α : ℝ)
    (hα : 0 < α) (h1 : α < 1) (hw : G.W = 1)
    (decay : ∀ i, i+1 < L → ((S (i+1)).card:ℝ) ≤ α*(S i).card) :
    ∃ H : ℕ → Edges V, (∀ i < L, H i ⊆ G.E ∧ ∀ x ∈ S i, ∀ y ∈ S i,
      distance G (H i) x y ≤ distance G G.E x y + ↑(2:ℕ)) ∧
      (∀ i j, i ≤ j → j < L → H j ⊆ H i) ∧
      (↑(∑ i ∈ range L, (H i).card):ℝ) ≤
        24*Fintype.card V*Real.sqrt (S 0).card/(1-Real.sqrt α)^2 := by
  obtain ⟨a,b⟩ := corollary_seven G hw nested hα h1 (L := L) decay
  refine ⟨each L (solve G ∘ S),?_,a.2,b⟩
  intro i hi
  exact ⟨(a.1 i hi).1,fun x hx y hy => distance_iff.mp ((a.1 i hi).2 x hx y hy)⟩

/- Real-valued specialization of the two generic multilevel reductions.
   The reductions use no sign hypotheses because they transport the
   witnessing walks themselves. This includes nonnegative data. -/
namespace Scope
inductive Route (w : Sym2 V → ℝ) (H : Edges V) : V → V → ℝ → Prop
  | nil (x) : Route w H x x 0
  | cons {x y z d} : s(x,y) ∈ H → Route w H y z d → Route w H x z (w s(x,y) + d)

variable (E : Edges V) (w : Sym2 V → ℝ) (c W : ℝ)
    (T : ℕ → Finset V) (nested : Antitone T)
omit [Fintype V] in
theorem transfer {H K : Edges V} {u v : V} {d : ℝ} (sub : H ⊆ K)
    (r : Route w H u v d) : Route w K u v d := by
  induction r with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (sub h) ih

def realLevels (nested : Antitone T) : Problem (Sym2 V) where
  edges := E
  test i H := ∀ x ∈ T i, ∀ y ∈ T i, ∀ d, Route w E x y d →
    ∃ d', Route w H x y d' ∧ d' ≤ d + max 0 (c*W)
  full _ _ _ _ _ _ r := ⟨_,r,le_add_of_nonneg_right (le_max_left ..)⟩
  relax ij sub ok x hx y hy d r := by
    obtain ⟨k,p,h⟩ := ok x (nested ij hx) y (nested ij hy) d r
    exact ⟨k,transfer w sub p,h⟩

omit [Fintype V] in
theorem realRounding (L : ℕ) (nested : Antitone T) :
    let P := realLevels E w c W T nested
    ∃ f, Exact P f ∧ Feasible P L (rounding L f) ∧
      ∀ R, Feasible P L R → cost L (rounding L f) ≤ 4*cost L R := by
  intro P
  obtain ⟨f,ex⟩ := exact_exists P
  exact ⟨f,ex,round_valid (fun i _ => (ex i).1),fun _ h => (theorem_four ex h).2⟩

theorem realDecay (L : ℕ) (nested : Antitone T) (C a b α : ℝ)
    (hc : 0 ≤ C) (ha : 0 < α) (hu : α < 1) (hb : 0 < b)
    (shrink : Decay L T α) (f : ℕ → Edges V)
    (ok : ∀ i < L, Valid (realLevels E w c W T nested) i (f i))
    (size : ∀ i < L, ((f i).card:ℝ) ≤ C * (Fintype.card V:ℝ)^a * ((T i).card:ℝ)^b) :
    Feasible (realLevels E w c W T nested) L (each L f) ∧
    (cost L (each L f):ℝ) ≤ C * (Fintype.card V:ℝ)^a * ((T 0).card:ℝ)^b / (1-α^b)^2 :=
  theorem_six ha hu hb shrink (mul_nonneg hc (Real.rpow_nonneg (by positivity) a)) ok size
end Scope

open MLWAS.Repair in
theorem Scope.expandedFive {S : ℕ → Finset V} (nested : Antitone S) (L : ℕ) :
    ∃ f : ℕ → Edges V, (∀ i < L, Result G (root V) (S i) (f i)) ∧
      ∃ H : ℕ → Edges V, H = rounding L f ∧
      (∀ i < L, H i ⊆ G.E ∧ ∀ x ∈ S i, ∀ y ∈ S i,
        distance G (H i) x y ≤ distance G G.E x y + ↑(2*G.W)) ∧
      (∀ i j, i ≤ j → j < L → H j ⊆ H i) ∧
      ∀ R : ℕ → Edges V, (∀ i < L, R i ⊆ G.E ∧ ∀ x ∈ S i, ∀ y ∈ S i,
        distance G (R i) x y ≤ distance G G.E x y + ↑(2*G.W)) →
        (∀ i j, i ≤ j → j < L → R j ⊆ R i) →
        (∑ i ∈ range L, (H i).card) ≤
          16*overhead G*(Nat.sqrt (Fintype.card V)+1)*(∑ i ∈ range L, (R i).card) ∧
        (↑(∑ i ∈ range L, (H i).card):ℝ) * Real.sqrt (S 0).card ≤
          32*overhead G*Fintype.card V*↑(∑ i ∈ range L, (R i).card) := by
  obtain ⟨f,trace,a,b⟩ := search_five G nested L
  refine ⟨f,trace,_,rfl,?_,a.2,?_⟩
  · intro i hi
    exact ⟨(a.1 i hi).1,fun x hx y hy => distance_iff.mp ((a.1 i hi).2 x hx y hy)⟩
  · intro R cover mono
    exact b R ⟨fun i hi => ⟨(cover i hi).1,
      fun x hx y hy => distance_iff.mpr ((cover i hi).2 x hx y hy)⟩,mono⟩

namespace Scope
variable {G : Graph V} {H : Edges V} {x y : V} {d : ℕ} {l δ : ℝ}
  {w : Sym2 V → ℝ}

omit [Fintype V] in
theorem scale_route (grid : ∀ e ∈ G.E, w e = δ*G.w e) (sub : H ⊆ G.E)
    (p : Walk G H x y d) : Route w H x y (δ*d) := by
  induction p with
  | nil => simpa using Route.nil (w := w) (H := H) _
  | cons e _ ih =>
    simpa only [grid _ (sub e),Nat.cast_add,mul_add] using Route.cons e ih

omit [Fintype V] in
theorem unscale_route (grid : ∀ e ∈ G.E, w e = δ*G.w e) (sub : H ⊆ G.E)
    (p : Route w H x y l) : ∃ d, Walk G H x y d ∧ l = δ*d := by
  induction p with
  | nil => exact ⟨_,.nil _,by simp⟩
  | cons e _ ih =>
    obtain ⟨d,q,rfl⟩ := ih
    exact ⟨_,.cons e q,by rw [grid _ (sub e),Nat.cast_add,mul_add]⟩

variable {S : ℕ → Finset V} {R : ℕ → Edges V} {L : ℕ}

omit [Fintype V] in
theorem grid_iff (nested : Antitone S) (pos : 0 < δ)
    (grid : ∀ e ∈ G.E, w e = δ*G.w e) :
    Feasible (realLevels G.E w 2 (δ*G.W) S nested) L R ↔
    Feasible (network G (2*G.W) S nested) L R := by
  have eq : max (0:ℝ) (2*(δ*G.W)) = δ*↑(2*G.W:ℕ) := by
    rw [max_eq_right (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    ring
  constructor
  · rintro ⟨ok,n⟩
    refine ⟨fun i hi => ⟨(ok i hi).1,?_⟩,n⟩
    intro x hx y hy d p
    obtain ⟨v,q,b⟩ := (ok i hi).2 x hx y hy _ (scale_route grid Subset.rfl p)
    obtain ⟨k,u,rfl⟩ := unscale_route grid (ok i hi).1 q
    rw [eq,← mul_add,← Nat.cast_add] at b
    exact ⟨_,u,Nat.cast_le.mp (le_of_mul_le_mul_left b pos)⟩
  · rintro ⟨ok,n⟩
    refine ⟨fun i hi => ⟨(ok i hi).1,?_⟩,n⟩
    intro x hx y hy l p
    obtain ⟨d,q,rfl⟩ := unscale_route grid Subset.rfl p
    obtain ⟨k,u,b⟩ := (ok i hi).2 x hx y hy _ q
    refine ⟨_,scale_route grid (ok i hi).1 u,?_⟩
    rw [eq,← mul_add,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) pos.le

open MLWAS.Repair in
theorem grid_five (nested : Antitone S) (pos : 0 < δ)
    (grid : ∀ e ∈ G.E, w e = δ*G.w e) (L : ℕ) :
    let P := realLevels G.E w 2 (δ*G.W) S nested
    ∃ f, (∀ i < L, Result G (root V) (S i) (f i)) ∧ Feasible P L (rounding L f) ∧
      ∀ R, Feasible P L R →
        (cost L (rounding L f):ℝ)*Real.sqrt (S 0).card ≤
          32*overhead G*Fintype.card V*cost L R := by
  intro P
  obtain ⟨f,o,a,b⟩ := search_five G nested L
  exact ⟨f,o,(grid_iff nested pos grid).mpr a,fun R h =>
    (b R ((grid_iff nested pos grid).mp h)).2⟩
end Scope

namespace Scope
variable {g : MLWAS.Continuous.Graph V} {x y : V} {d : ℝ} {H : Edges V}

omit [Fintype V] in
theorem routes : Route g.w H x y d ↔ MLWAS.Continuous.Walk g H x y d := by
  constructor
  · intro r
    induction r with
    | nil => exact .nil _
    | cons e _ ih => exact .cons e ih
  · intro r
    induction r with
    | nil => exact .nil _
    | cons e _ ih => exact .cons e ih

open MLWAS.Continuous (width estimate Output tuned overhead)

theorem exactReal (g : MLWAS.Continuous.Graph V) {S : ℕ → Finset V}
    (nested : Antitone S) (L : ℕ) :
    ∃ f : ℕ → Edges V, (∀ i < L, Output g (S i) (f i)) ∧
      ∃ H : ℕ → Edges V, H = rounding L f ∧
      (∀ i < L, H i ⊆ g.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, ∀ t, Route g.w g.E x y t →
        ∃ j, Route g.w (H i) x y j ∧ j ≤ t + 2*g.W) ∧
      (∀ i j, i ≤ j → j < L → H j ⊆ H i) ∧
      ∀ R : ℕ → Edges V, (∀ i < L, R i ⊆ g.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, ∀ t,
        Route g.w g.E x y t → ∃ j, Route g.w (R i) x y j ∧ j ≤ t + 2*g.W) →
        (∀ i j, i ≤ j → j < L → R j ⊆ R i) →
        (∑ i ∈ range L, (H i).card) ≤
          4 * min (2*Fintype.card V) (estimate g) * (∑ i ∈ range L, (R i).card) ∧
        (width g ≤ Fintype.card V → ∀ a : ℝ, 0 ≤ a →
          (width g:ℝ)*(S 0).card ≤ a^2*Fintype.card V →
          (↑(∑ i ∈ range L, (H i).card):ℝ) * Real.sqrt (S 0).card ≤
            8*overhead g*a*Fintype.card V*↑(∑ i ∈ range L, (R i).card)) := by
  obtain ⟨f,trace,v,b⟩ := MLWAS.Continuous.capped_five g nested L
  refine ⟨f,trace,_,rfl,?_,v.2,?_⟩
  · intro i hi
    refine ⟨(v.1 i hi).1,?_⟩
    intro x hx y hy t r
    obtain ⟨j,w,l⟩ := (v.1 i hi).2 _ hx _ hy _ (routes.mp r)
    exact ⟨_,routes.mpr w,l⟩
  intro R cover mono
  have ok : Feasible (MLWAS.Continuous.network g S nested) L R := by
    refine ⟨fun i h => ⟨(cover i h).1,?_⟩,mono⟩
    intro x hx y hy t r
    obtain ⟨j,w,l⟩ := (cover i h).2 _ hx _ hy _ (routes.mpr r)
    exact ⟨_,routes.mp w,l⟩
  refine ⟨b R ok,?_⟩
  intro q a aa small
  have h := (b R ok).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (min_le_right _ _)))
  have u : Real.sqrt ((Fintype.card V:ℝ)*width g)*Real.sqrt (S 0).card ≤ a*Fintype.card V := by
    rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    convert mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) using 1 <;> ring
  have bound : (cost L (rounding L f):ℝ) ≤ 4*(overhead g*(MLWAS.Continuous.tune g).U)*cost L R := by
    unfold estimate at h
    exact_mod_cast h
  apply (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)).trans
  have p := mul_le_mul_of_nonneg_right (tuned g q) (Real.sqrt_nonneg (S 0).card)
  rw [mul_assoc] at p
  have j := p.trans (mul_le_mul_of_nonneg_left u (by norm_num))
  unfold cost
  convert mul_le_mul_of_nonneg_left j (show 0 ≤ 4*(overhead g:ℝ)*↑(∑ i ∈ range L, (R i).card)
    by positivity) using 1 <;> ring

open MLWAS.Continuous.Cube (logs tunedSize)

theorem arbitraryReal (g : MLWAS.Continuous.Graph V) {S : ℕ → Finset V}
    (nested : Antitone S) (L : ℕ) :
    let k := (tunedSize V).k
    ∃ f : ℕ → Edges V, (∀ i < L, MLWAS.Continuous.Cube.Result g (tunedSize V) (S i) (f i)) ∧
      ∃ H : ℕ → Edges V, H = rounding L f ∧
      (∀ i < L, H i ⊆ g.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, ∀ t, Route g.w g.E x y t →
        ∃ j, Route g.w (H i) x y j ∧ j ≤ t + 2*g.W) ∧
      (∀ i j, i ≤ j → j < L → H j ⊆ H i) ∧
      ∀ R : ℕ → Edges V, (∀ i < L, R i ⊆ g.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, ∀ t,
        Route g.w g.E x y t → ∃ j, Route g.w (R i) x y j ∧ j ≤ t + 2*g.W) →
        (∀ i j, i ≤ j → j < L → R j ⊆ R i) →
        (∑ i ∈ range L, (H i).card) ≤
          4 * logs V * (k*k) * (∑ i ∈ range L, (R i).card) ∧
        ((S 0).card ≤ k*k →
          (↑(∑ i ∈ range L, (H i).card):ℝ) * Real.sqrt (S 0).card ≤
            32*logs V*Fintype.card V*↑(∑ i ∈ range L, (R i).card)) := by
  obtain ⟨f,trace,v,b⟩ := MLWAS.Continuous.Cube.five g nested L
  refine ⟨f,trace,_,rfl,?_,v.2,?_⟩
  · intro i hi
    refine ⟨(v.1 i hi).1,?_⟩
    intro x hx y hy t r
    obtain ⟨j,w,l⟩ := (v.1 i hi).2 _ hx _ hy _ (routes.mp r)
    exact ⟨_,routes.mpr w,l⟩
  intro R cover mono
  have ok : Feasible (MLWAS.Continuous.network g S nested) L R := by
    refine ⟨fun i h => ⟨(cover i h).1,?_⟩,mono⟩
    intro x hx y hy t r
    obtain ⟨j,w,l⟩ := (cover i h).2 _ hx _ hy _ (routes.mpr r)
    exact ⟨_,routes.mp w,l⟩
  exact b R ok

theorem terminalProfile (g : MLWAS.Continuous.Graph V) {S : ℕ → Finset V}
    (nested : Antitone S) (L : ℕ) :
    let k := (tunedSize V).k
    ∃ f : ℕ → Edges V, (∀ i < L, MLWAS.Continuous.Cube.Result g (tunedSize V) (S i) (f i)) ∧
      ∃ H : ℕ → Edges V, H = MLWAS.Continuous.Pack.output g S L f ∧
      (∀ i < L, H i ⊆ g.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, ∀ t, Route g.w g.E x y t →
        ∃ j, Route g.w (H i) x y j ∧ j ≤ t + 2*g.W) ∧
      (∀ i j, i ≤ j → j < L → H j ⊆ H i) ∧
      ∀ R : ℕ → Edges V, (∀ i < L, R i ⊆ g.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, ∀ t,
        Route g.w g.E x y t → ∃ j, Route g.w (R i) x y j ∧ j ≤ t + 2*g.W) →
        (∀ i j, i ≤ j → j < L → R j ⊆ R i) →
        (↑(∑ i ∈ range L, (H i).card):ℝ) ≤ 4*MLWAS.Continuous.Pack.logCost g *
          ∑ i ∈ range L, min ((Fintype.card V:ℝ)*Real.sqrt (MLWAS.Continuous.Pack.count g S i))
            (min ((MLWAS.Continuous.Pack.count g S i:ℝ)*(R i).card) (((k:ℝ)*k)*(R i).card)) ∧
        ∀ A : ℝ, 0 ≤ A →
          ((∀ i < L, (MLWAS.Continuous.Pack.count g S i:ℝ)*Real.sqrt (S 0).card ≤ Fintype.card V ∨
            ((S 0).card:ℝ) ≤ A^2*MLWAS.Continuous.Pack.count g S i) →
            (↑(∑ i ∈ range L, (H i).card):ℝ)*Real.sqrt (S 0).card ≤
              4*MLWAS.Continuous.Pack.logCost g*(1+2*A)*Fintype.card V*↑(∑ i ∈ range L, (R i).card)) ∧
          ((∀ i < L, (MLWAS.Continuous.Pack.count g S i:ℝ)*Real.sqrt (S 0).card ≤ A*Fintype.card V ∨
            (MLWAS.Continuous.Pack.count g S i:ℝ)*(S 0).card ≤ (A*(R i).card)^2) →
            (↑(∑ i ∈ range L, (H i).card):ℝ)*Real.sqrt (S 0).card ≤
              4*MLWAS.Continuous.Pack.logCost g*A*Fintype.card V*↑(∑ i ∈ range L, (R i).card)) := by
  obtain ⟨f,trace,v,b⟩ := MLWAS.Continuous.Pack.five g nested L
  refine ⟨f,trace,_,rfl,?_,v.2,?_⟩
  · intro i hi
    refine ⟨(v.1 i hi).1,?_⟩
    intro x hx y hy t r
    obtain ⟨j,w,l⟩ := (v.1 i hi).2 _ hx _ hy _ (routes.mp r)
    exact ⟨_,routes.mpr w,l⟩
  intro R cover mono
  have ok : Feasible (MLWAS.Continuous.network g S nested) L R := by
    refine ⟨fun i h => ⟨(cover i h).1,?_⟩,mono⟩
    intro x hx y hy t r
    obtain ⟨j,w,l⟩ := (cover i h).2 _ hx _ hy _ (routes.mpr r)
    exact ⟨_,routes.mp w,l⟩
  obtain ⟨size,test⟩ := b R ok
  refine ⟨size,fun A pos => ⟨?_,(test A pos).2⟩⟩
  exact fun h => (test A pos).1 (MLWAS.Continuous.Pack.density_test pos h)

theorem newThreshold (G : Graph V) (S : Finset V) :
    Guarded.solve G S ⊆ G.E ∧
    (∀ x ∈ S, ∀ y ∈ S, distance G (Guarded.solve G S) x y ≤
      distance G G.E x y + ↑(2*G.W)) ∧
    ((Guarded.solve G S).card:ℝ) ≤ 12*Fintype.card V*Real.sqrt ((S.card:ℝ)*G.W) := by
  obtain ⟨v,b⟩ := Guarded.uniform G S
  exact ⟨v.1,fun x hx y hy => distance_iff.mp (v.2 x hx y hy),b⟩
end Scope

namespace Scope
open MLWAS.Continuous.Cut (result participation)

theorem separatorRate (g : MLWAS.Continuous.Graph V) {S : ℕ → Finset V}
    (nested : Antitone S) (L : ℕ) :
    ∃ H : ℕ → Edges V, H = result g S L ∧
      (∀ i < L, H i ⊆ g.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, ∀ t, Route g.w g.E x y t →
        ∃ j, Route g.w (H i) x y j ∧ j ≤ t + 2*g.W) ∧
      (∀ i j, i ≤ j → j < L → H j ⊆ H i) ∧
      ∀ R : ℕ → Edges V, (∀ i < L, R i ⊆ g.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, ∀ t,
        Route g.w g.E x y t → ∃ j, Route g.w (R i) x y j ∧ j ≤ t + 2*g.W) →
        (∀ i j, i ≤ j → j < L → R j ⊆ R i) →
        ((∀ Z : ℕ → Finset V, (∑ i ∈ range L, (H i).card) ≤
          4*(Repair.hubBits V+1) * ∑ i ∈ range L, (Fintype.card V*(Z i).card +
            4*MLWAS.Continuous.levels g*participation g (S i) (R i) (Z i))) ∧
        ∀ w : ℕ, (∀ i < L, ∃ f : V → ℕ,
          (∀ x, (∃ y, s(x,y) ∈ R i) → f x < 2*(R i).card) ∧
          (∀ x y, (∃ z, s(x,z) ∈ R i) → (∃ z, s(y,z) ∈ R i) → f x = f y → x = y) ∧
          ∀ j, (univ.filter fun x => f x < j ∧ ∃ y, s(x,y) ∈ R i ∧ j ≤ f y).card ≤ w) →
          ∀ A : ℝ, 0 ≤ A → ((S 0).card:ℝ)*w ≤ A^2*Fintype.card V →
          (↑(∑ i ∈ range L, (H i).card):ℝ)*Real.sqrt (S 0).card ≤
            (↑(4*(Repair.hubBits V+1)*(2+4*MLWAS.Continuous.levels g)):ℝ)*
            (1+A)*Fintype.card V*↑(∑ i ∈ range L, (R i).card)) := by
  obtain ⟨v,b⟩ := MLWAS.Continuous.Cut.five g nested L
  refine ⟨_,rfl,?_,v.2,?_⟩
  · intro i hi
    refine ⟨(v.1 i hi).1,?_⟩
    intro x hx y hy t r
    obtain ⟨j,w,l⟩ := (v.1 i hi).2 _ hx _ hy _ (routes.mp r)
    exact ⟨_,routes.mpr w,l⟩
  intro R cover mono
  have ok : Feasible (MLWAS.Continuous.network g S nested) L R := by
    refine ⟨fun i h => ⟨(cover i h).1,?_⟩,mono⟩
    intro x hx y hy t r
    obtain ⟨j,w,l⟩ := (cover i h).2 _ hx _ hy _ (routes.mpr r)
    exact ⟨_,routes.mp w,l⟩
  refine ⟨b R ok,?_⟩
  intro w order A pos sw
  apply MLWAS.Continuous.Cut.layout_rate nested ok _ pos sw
  intro i hi
  obtain ⟨f,mem,inj,cut⟩ := order i hi
  exact ⟨⟨f,mem,inj,cut⟩⟩

end Scope

namespace Scope
open MLWAS.Continuous.Probe (forced multiplier seed Routes)

theorem probeRate (g : MLWAS.Continuous.Graph V) {S : ℕ → Finset V}
    (nested : Antitone S) (L : ℕ) :
    ∃ H : ℕ → Edges V, H = MLWAS.Continuous.Probe.output g S L ∧
      (∀ i < L, H i ⊆ g.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, ∀ t, Route g.w g.E x y t →
        ∃ j, Route g.w (H i) x y j ∧ j ≤ t + 2*g.W) ∧
      (∀ i j, i ≤ j → j < L → H j ⊆ H i) ∧
      ∀ R : ℕ → Edges V, (∀ i < L, R i ⊆ g.E ∧ ∀ x ∈ S i, ∀ y ∈ S i, ∀ t,
        Route g.w g.E x y t → ∃ j, Route g.w (R i) x y j ∧ j ≤ t + 2*g.W) →
        (∀ i j, i ≤ j → j < L → R j ⊆ R i) →
        (∀ J : ℕ → Sym2 V → Finset V, (∀ i < L, Routes g (S i) (R i) (seed g S i) (J i)) →
          (∑ i ∈ range L, (H i).card) ≤ 4*((∑ i ∈ range L, (seed g S i).card) +
            4*MLWAS.Continuous.levels g*(Repair.hubBits V+1)*
            (∑ i ∈ range L, ∑ e ∈ R i \ seed g S i, (J i e).card))) ∧
        ((∀ x ∈ S 0, ∃ y ∈ S 0, y ≠ x ∧ ∃ t, Route g.w g.E x y t) →
          (∀ i < L, 0 < i → ∀ x ∈ S i, ∀ y ∈ S i, ∀ t, Route g.w g.E x y t →
            ∃ j, Route g.w (forced g (S i)) x y j ∧ j ≤ t+2*g.W) →
          (↑(∑ i ∈ range L, (H i).card):ℝ)*Real.sqrt (S 0).card ≤
            4*multiplier g 2*Fintype.card V*↑(∑ i ∈ range L, (R i).card)) := by
  obtain ⟨v,b⟩ := MLWAS.Continuous.Probe.five g nested L
  refine ⟨_,rfl,?_,v.2,?_⟩
  · intro i hi
    refine ⟨(v.1 i hi).1,?_⟩
    intro x hx y hy t r
    obtain ⟨j,w,l⟩ := (v.1 i hi).2 _ hx _ hy _ (routes.mp r)
    exact ⟨_,routes.mpr w,l⟩
  intro R cover mono
  have ok : Feasible (MLWAS.Continuous.network g S nested) L R := by
    refine ⟨fun i h => ⟨(cover i h).1,?_⟩,mono⟩
    intro x hx y hy t r
    obtain ⟨j,w,l⟩ := (cover i h).2 _ hx _ hy _ (routes.mpr r)
    exact ⟨_,routes.mp w,l⟩
  refine ⟨fun J live => ((b R ok).2 J live).1,?_⟩
  intro active upper
  apply MLWAS.Continuous.Probe.rigid nested ok
  · apply card_le_card
    intro x hx
    obtain ⟨y,hy,n,t,p⟩ := active x hx
    exact mem_filter.mpr ⟨hx,y,hy,n,t,routes.mp p⟩
  intro i hi pos
  refine ⟨filter_subset ..,?_⟩
  intro x hx y hy t r
  obtain ⟨j,w,l⟩ := upper i hi pos _ hx _ hy _ (routes.mpr r)
  exact ⟨_,routes.mp w,l⟩

end Scope
