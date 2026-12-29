import Mathlib.Data.Nat.Basic
import OptimalInner.Trees

/-! Explicit finite walks and concatenation, with all edge traversals
counted. No finiteness or degree hypothesis is needed for these identities. -/
namespace OptimalInner

variable {V W : Type} {R : V → V → Prop} {T : W → W → Prop}
variable {a b c : V} {n m : ℕ}

/-- Length n with n+1 indexed vertices, ignoring the values after n. -/
def Runs (R : V → V → Prop) (π : ℕ → V) (n : ℕ) :=
  ∀ i < n, R (π i) (π (i+1))

def Travel (R : V → V → Prop) (a b : V) (n : ℕ) :=
  ∃ π : ℕ → V, π 0 = a ∧ π n = b ∧ Runs R π n

namespace Travel
theorem stay (R : V → V → Prop) (a : V) : Travel R a a 0 :=
  ⟨fun _ => a,rfl,rfl,fun _ hi => by omega⟩

theorem prepend (e : R a b) (w : Travel R b c n) : Travel R a c (n+1) := by
  obtain ⟨π,start,stop,h⟩ := w
  refine ⟨fun i => Nat.casesOn i a π,rfl,stop,?_⟩
  rintro (_|i) hi
  · exact (show R a (π 0) by rw [start]; exact e)
  · exact h i (by omega)

theorem tail {π : ℕ → V} (h : Runs R π (n+1)) :
    Runs R (fun i => π (i+1)) n := fun i hi => h _ (by omega)

theorem cons_iff : Travel R a c (n+1) ↔ ∃ b, R a b ∧ Travel R b c n := by
  constructor
  · rintro ⟨π,rfl,rfl,h⟩
    exact ⟨π 1,h 0 (by omega),fun i => π (i+1),rfl,rfl,tail h⟩
  · rintro ⟨b,e,h⟩
    exact prepend e h

theorem join (w : Travel R a b n) (v : Travel R b c m) : Travel R a c (n+m) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨π,rfl,rfl,-⟩ := w
    simpa using v
  | succ n ih =>
    obtain ⟨u,e,h⟩ := cons_iff.mp w
    rw [Nat.succ_add]
    exact prepend e (ih h)

theorem reverse (sym : ∀ x y, R x y → R y x) (w : Travel R a b n) : Travel R b a n := by
  obtain ⟨π,rfl,rfl,h⟩ := w
  refine ⟨fun i => π (n-i),rfl,by simp,?_⟩
  intro i hi
  have e := sym _ _ (h (n-(i+1)) (by omega))
  rw [show n-(i+1)+1 = n-i by omega] at e
  exact e

theorem map (f : V → W) (edges : ∀ x y, R x y → T (f x) (f y))
    (w : Travel R a b n) : Travel T (f a) (f b) n := by
  obtain ⟨π,rfl,rfl,h⟩ := w
  exact ⟨fun i => f (π i),rfl,rfl,fun i hi => edges _ _ (h i hi)⟩

theorem slice {π : ℕ → V} (h : Runs R π n) (k l : ℕ) (le : k+l ≤ n) :
    Travel R (π k) (π (k+l)) l := by
  exact ⟨fun i => π (k+i),rfl,rfl,fun i hi => h (k+i) (by omega)⟩

end Travel
end OptimalInner

/-! A.4–A.6. The attached leaves are the actual row and column points.
Compare any tree walk with an explicit path inside the finite grid. -/
namespace OptimalInner.Attach
open Core Band

abbrev Tag (m ν : ℕ) := Bool × Idx m × Fin ν
structure Size (m ν f d : ℕ) : Prop where
  mpos : 0 < m
  dpos : 0 < d
  power : ν = 2^d
  size : ν*ν = m*f

variable {m ν f d : ℕ}

def scale (m ν : ℕ) := 64*ν*m

theorem nu_pos (h : Size m ν f d) : 0 < ν := by
  rw [h.power]
  exact pow_pos (by decide) _

theorem scale_pos (h : Size m ν f d) : 0 < scale m ν :=
  Nat.mul_pos (Nat.mul_pos (by decide) (nu_pos h)) h.mpos

def endpoint (f : ℕ) (t : Tag m ν) (l : Fin ν) : Pt :=
  if t.1 then node t.2.1 f (key l t.2.2) else node t.2.1 0 (key t.2.2 l)

theorem endpoint_in (h : Size m ν f d) (t : Tag m ν) (l : Fin ν) :
    Grid m f (endpoint f t l) := by
  unfold endpoint
  split
  · exact node_inside _ _ _ h.size le_rfl
  · exact node_inside _ _ _ h.size (Nat.zero_le _)

theorem endpoint_inj (t : Tag m ν) : Function.Injective (endpoint f t) := by
  intro i j e
  unfold endpoint at e
  split at e
  · exact (key_inj (node_inj _ _ e)).1
  · exact (key_inj (node_inj _ _ e)).2

theorem taxicab_symm (p q : Pt) : taxicab p q = taxicab q p := by unfold taxicab; omega

theorem band_gap (a : Idx m) (u : ℕ) (i j : Index ν) (hi : i.val ≤ j.val) :
    (taxicab (node a u i) (node a u j) : ℤ) ≤
      33*(m : ℤ)*((j.val : ℤ)-i.val) := by
  have hm : 1 ≤ (m : ℤ) := by have := a.2.1.isLt; omega
  obtain ⟨hw,hw'⟩ := dir_ok a
  have hg : 0 ≤ (j.val : ℤ)-i.val := by omega
  have h₁ := mul_nonneg (show 0 ≤ 2*direction a by omega) hg
  have h₂ := mul_le_mul_of_nonneg_right
    (show 1+2*direction a ≤ 33*(m : ℤ) by omega) hg
  have h₃ : 2*direction a*i.val ≤ 2*direction a*j.val := by linarith
  have h₄ : (j.val : ℤ)-i.val + (2*direction a*j.val-2*direction a*i.val) ≤
      33*(m : ℤ)*((j.val : ℤ)-i.val) := by linarith only [h₂]
  simp only [taxicab,node,point]
  omega

theorem endpoint_gap (t : Tag m ν) (i j : Fin ν) (hi : i.val ≤ j.val) :
    taxicab (endpoint f t i) (endpoint f t j) ≤ 33*ν*m*(j.val-i.val) := by
  have hn : 1 ≤ (ν : ℤ) := by have := i.isLt; omega
  have hg : 0 ≤ (j.val : ℤ)-i.val := by omega
  have h₁ : (j.val : ℤ)-i.val ≤ ν*((j.val : ℤ)-i.val) := by
    simpa using mul_le_mul_of_nonneg_right hn hg
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 33*m by omega)
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  unfold endpoint
  split
  · have le : (key i t.2.2).val ≤ (key j t.2.2).val := by
      rw [key_val,key_val]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
    have h := band_gap t.2.1 f _ _ le
    simp only [key_val,Nat.cast_add,Nat.cast_mul] at h
    linarith only [h]
  · have le : (key t.2.2 i).val ≤ (key t.2.2 j).val := by
      rw [key_val,key_val]
      exact Nat.add_le_add_right hi _
    have h := band_gap t.2.1 0 _ _ le
    simp only [key_val,Nat.cast_add,Nat.cast_mul] at h
    linarith only [h,h₂]

theorem excursion (t : Tag m ν) {i j : Fin ν}
    {π : ℕ → Tree.Node} {n : ℕ} (walk : Tree.Walk d (scale m ν) π n)
    (start : π 0 = Tree.leaf i.val) (stop : π n = Tree.leaf j.val) (pos : 0 < n) :
    taxicab (endpoint f t i) (endpoint f t j) < n := by
  obtain ⟨lo,hi⟩ := Tree.separated walk start stop
  have step (b : ℕ) : 128*ν*m*b ≤ n → 33*ν*m*b < n := by
    intro le
    linarith only [le,pos]
  unfold scale at lo hi
  rcases le_total i.val j.val with e | e
  · exact (endpoint_gap t i j e).trans_lt (step _ (by linarith only [hi]))
  · rw [taxicab_symm]
    exact (endpoint_gap t j i e).trans_lt (step _ (by linarith only [lo]))

end OptimalInner.Attach

namespace OptimalInner.Attach
open Core

inductive Site (m ν : ℕ) where
  | grid (p : Pt)
  | branch (t : Tag m ν) (p : Tree.Node)
  deriving DecidableEq
open Site

variable {m ν f d : ℕ} {p q : Pt} {t : Tag m ν} {v u : Tree.Node}
variable {a b : Site m ν} {n : ℕ}

def lift (f : ℕ) (t : Tag m ν) (v : Tree.Node) : Site m ν :=
  if h : v.1 = 0 ∧ v.2.2 = 0 ∧ v.2.1 < ν then
    grid (endpoint f t ⟨v.2.1,h.2.2⟩)
  else branch t v

def UnitStep (m f : ℕ) (p q : Pt) := Grid m f p ∧ Grid m f q ∧ Step m p q

def Edge (f d : ℕ) (a b : Site m ν) :=
  (∃ p q, a = grid p ∧ b = grid q ∧ UnitStep m f p q) ∨
  (∃ t : Tag m ν, ∃ u v, a = lift f t u ∧ b = lift f t v ∧ Tree.Adj d (scale m ν) u v)

theorem lift_leaf (f : ℕ) (t : Tag m ν) (i : Fin ν) :
    lift f t (Tree.leaf i.val) = grid (endpoint f t i) := by
  simp [lift,Tree.leaf,i.isLt]

theorem lift_root (h : Size m ν f d) (t : Tag m ν) :
    lift f t (Tree.root d) = branch t (Tree.root d) := by
  simp [lift,Tree.root,h.dpos.ne']

theorem lift_grid (e : lift f t v = grid p) :
    ∃ i : Fin ν, v = Tree.leaf i.val ∧ p = endpoint f t i := by
  unfold lift at e
  split at e
  · next h =>
    exact ⟨⟨_,h.2.2⟩,Prod.ext h.1 (Prod.ext rfl h.2.1),(Site.grid.inj e).symm⟩
  · contradiction

theorem lift_branch (e : lift f t v = branch (m := m) (ν := ν) t u) : v = u := by
  unfold lift at e
  split at e
  · contradiction
  · exact (Site.branch.inj e).2

theorem step_reverse (m : ℕ) (p q : Pt) (h : Step m p q) : Step m q p := by
  rcases h with h | ⟨w,hw,h⟩
  · left
    rcases p with ⟨x,y⟩
    rcases h with rfl | rfl | rfl | rfl <;> simp [Core.Unit]
  · exact Or.inr ⟨w,hw,h.symm⟩

theorem edge_reverse (f d : ℕ) (a b : Site m ν) (h : Edge f d a b) : Edge f d b a := by
  rcases h with ⟨p,q,ha,hb,hp,hq,hs⟩ | ⟨t,u,v,ha,hb,e⟩
  · exact Or.inl ⟨q,p,hb,ha,hq,hp,step_reverse _ _ _ hs⟩
  · exact Or.inr ⟨t,v,u,hb,ha,e.symm⟩

theorem grid_path_exists (hp : Grid m f p) (hq : Grid m f q) :
    Travel (UnitStep m f) p q (taxicab p q) := by
  obtain ⟨π,start,stop,w,g⟩ := grid_path hp hq
  exact ⟨π,start,stop,fun i hi => ⟨g _ hi.le,g _ hi,w _ hi⟩⟩

theorem grid_step (p q : Pt) (e : UnitStep m f p q) :
    Edge f d (grid (m := m) (ν := ν) p) (grid q) := Or.inl ⟨p,q,rfl,rfl,e⟩

theorem tree_step (f : ℕ) (t : Tag m ν) (u v : Tree.Node)
    (e : Tree.Adj d (scale m ν) u v) : Edge f d (lift f t u) (lift f t v) :=
  Or.inr ⟨t,u,v,rfl,rfl,e⟩

theorem from_branch (e : Edge f d (branch t v) b) :
    ∃ w, Tree.Adj d (scale m ν) v w ∧ b = lift f t w := by
  rcases e with ⟨_,_,absurd,-⟩ | ⟨s,x,y,hx,hy,step⟩
  · contradiction
  unfold lift at hx
  split at hx
  · contradiction
  · obtain ⟨rfl,rfl⟩ := Site.branch.inj hx
    exact ⟨y,step,hy⟩

/-- Stop at the first leaf of a walk that cannot finish on an internal
vertex of this tree. The full prefix is retained for the equality case. -/
theorem peel {π : ℕ → Site m ν} (w : Runs (Edge f d) π n)
    (start : π 0 = lift f t v) (stop : ∀ z, π n ≠ branch t z) :
    ∃ k ≤ n, ∃ (i : Fin ν) (σ : ℕ → Tree.Node),
      σ 0 = v ∧ σ k = Tree.leaf i.val ∧ Tree.Walk d (scale m ν) σ k ∧
      (∀ j ≤ k, π j = lift f t (σ j)) ∧ π k = grid (endpoint f t i) := by
  induction n generalizing v π with
  | zero =>
    have eq : ∃ p, lift f t v = grid p := by
      unfold lift
      split
      · exact ⟨_,rfl⟩
      · next h => exact (stop v (by rw [start,lift,dite_eq_right h])).elim
    obtain ⟨p,hp⟩ := eq
    obtain ⟨i,hi,rfl⟩ := lift_grid hp
    exact ⟨0,le_rfl,i,fun _ => v,rfl,hi,fun _ h => by omega,
      fun j h => by rw [show j = 0 by omega]; exact start,start.trans hp⟩
  | succ n ih =>
    by_cases leaf : ∃ p, lift f t v = grid p
    · obtain ⟨p,hp⟩ := leaf
      obtain ⟨i,hi,rfl⟩ := lift_grid hp
      exact ⟨0,Nat.zero_le _,i,fun _ => v,rfl,hi,fun _ h => by omega,
        fun j h => by rw [show j = 0 by omega]; exact start,start.trans hp⟩
    have hb : lift f t v = branch t v := by
      unfold lift at *
      split
      · next h => exact (leaf ⟨_,dite_eq_left h⟩).elim
      · rfl
    have e := w 0 (by omega)
    rw [start,hb] at e
    obtain ⟨u,hu,eu⟩ := from_branch e
    obtain ⟨k,le,i,σ,es,et,run,trace,last⟩ := ih (Travel.tail w) eu stop
    refine ⟨k+1,by omega,i,fun j => Nat.casesOn j v σ,rfl,et,?_,?_,last⟩
    · rintro (_|j) hj
      · exact (show Tree.Adj d (scale m ν) v (σ 0) by rw [es]; exact hu)
      · exact run j (by omega)
    · rintro (_|j) hj
      · exact start
      · exact trace j (by omega)

end OptimalInner.Attach

namespace OptimalInner.Attach
open Core Site
variable {m ν d f : ℕ}

/-- Either there is a strictly shorter grid route, or the given walk
already consists of grid steps, with the original sequence preserved. -/
theorem project (h : Size m ν f d) {n : ℕ} {π : ℕ → Site m ν} {p q : Pt}
    (w : Runs (Edge f d) π n) (start : π 0 = grid p) (stop : π n = grid q) :
    (∃ k < n, Travel (UnitStep m f) p q k) ∨
      ∃ σ : ℕ → Pt, σ 0 = p ∧ σ n = q ∧ Runs (UnitStep m f) σ n ∧
        ∀ i ≤ n, π i = grid (σ i) := by
  cases n with
  | zero =>
    right
    exact ⟨fun _ => p,rfl,Site.grid.inj (start.symm.trans stop),fun _ hi => by omega,
      fun i hi => by rw [show i = 0 by omega]; exact start⟩
  | succ n =>
    have e := w 0 (by omega)
    rw [start] at e
    rcases e with ⟨a,b,ha,hb,step⟩ | ⟨t,u,v,hu,hv,step⟩
    · obtain rfl := Site.grid.inj ha
      rcases project h (Travel.tail w) hb stop with ⟨k,hk,travel⟩ | ⟨σ,es,et,run,tr⟩
      · exact Or.inl ⟨k+1,by omega,Travel.prepend step travel⟩
      · right
        refine ⟨fun i => Nat.casesOn i p σ,rfl,et,?_,?_⟩
        · rintro (_|i) hi
          · exact (show UnitStep m f p (σ 0) by rw [es]; exact step)
          · exact run i (by omega)
        · rintro (_|i) hi
          · exact start
          · exact tr i (by omega)
    · obtain ⟨l,eu,ep⟩ := lift_grid hu.symm
      have last : ∀ z, π (n+1) ≠ branch t z := by simp [stop]
      obtain ⟨k,le,i,σ,es,et,run,-,back⟩ := peel (Travel.tail w) hv last
      have seg : Tree.Walk d (scale m ν) (fun j => Nat.casesOn j u σ) (k+1) := by
        rintro (_|j) hj
        · exact (show Tree.Adj d (scale m ν) u (σ 0) by rw [es]; exact step)
        · exact run j (by omega)
      have less := excursion (f := f) t seg eu et (by omega)
      let tail := fun j => π (k+1+j)
      have wt : Runs (Edge f d) tail (n-k) := by
        intro j hj
        exact w (k+1+j) (by omega)
      have endt : tail (n-k) = grid q := by
        unfold tail
        rw [show k+1+(n-k) = n+1 by omega,stop]
      have rest : ∃ b ≤ n-k, Travel (UnitStep m f) (endpoint f t i) q b := by
        rcases project h wt back endt with ⟨b,hb,travel⟩ | ⟨τ,e₁,e₂,r,-⟩
        · exact ⟨b,hb.le,travel⟩
        · exact ⟨_,le_rfl,τ,e₁,e₂,r⟩
      obtain ⟨b,hb,travel⟩ := rest
      have alt := grid_path_exists (endpoint_in h t l) (endpoint_in h t i)
      rw [ep]
      exact Or.inl ⟨_,Nat.lt_of_lt_of_le (Nat.add_lt_add_right less b)
        (by omega),Travel.join alt travel⟩
termination_by n
decreasing_by all_goals omega

theorem claim_A_6 (h : Size m ν f d) {p q : Pt} {n : ℕ}
    (walk : Travel (Edge f d) (grid (m := m) (ν := ν) p) (grid q) n) :
    ∃ k ≤ n, Travel (UnitStep m f) p q k := by
  obtain ⟨π,es,et,w⟩ := walk
  rcases project h w es et with ⟨k,hk,t⟩ | ⟨σ,e₁,e₂,r,-⟩
  · exact ⟨k,hk.le,t⟩
  · exact ⟨_,le_rfl,σ,e₁,e₂,r⟩

end OptimalInner.Attach

namespace OptimalInner.Attach
open Core Site

variable {m ν f d n : ℕ} {t : Tag m ν} {π : ℕ → Site m ν}

def D (m ν d : ℕ) := Tree.depth d (scale m ν)
def route (f : ℕ) (t : Tag m ν) (i : Fin ν) (j : ℕ) :=
  lift f t (Tree.climb (scale m ν) (Tree.leaf i.val) j)

theorem root_to_grid (h : Size m ν f d) (t : Tag m ν) (i : Fin ν) :
    Travel (Edge f d) (branch t (Tree.root d)) (grid (endpoint f t i)) (D m ν d) := by
  have hi : i.val < 2^d := by rw [← h.power]; exact i.isLt
  obtain ⟨w,stop⟩ := Tree.root_path (scale_pos h) hi
  have tr : Travel (Tree.Adj d (scale m ν)) (Tree.leaf i.val) (Tree.root d) (D m ν d) :=
    ⟨_,rfl,stop,w⟩
  have image := Travel.map (lift f t) (tree_step f t) tr
  rw [lift_leaf,lift_root h] at image
  exact Travel.reverse (edge_reverse f d) image

theorem reverse_runs (w : Runs (Edge f d) π n) :
    Runs (Edge f d) (fun i => π (n-i)) n := by
  intro i hi
  have e := edge_reverse _ _ _ _ (w (n-(i+1)) (by omega))
  rw [show n-(i+1)+1 = n-i by omega] at e
  exact e

theorem first_grid (h : Size m ν f d) (w : Runs (Edge f d) π n)
    (start : π 0 = branch t (Tree.root d)) (stop : ∀ z, π n ≠ branch t z) :
    ∃ k ≤ n, ∃ i : Fin ν, D m ν d ≤ k ∧ π k = grid (endpoint f t i) ∧
      (k ≤ D m ν d → ∀ j ≤ k, π j = route f t i (k-j)) := by
  rw [← lift_root h] at start
  obtain ⟨k,le,i,σ,es,et,run,tr,last⟩ := peel w start stop
  have rev : Tree.Walk d (scale m ν) (fun j => σ (k-j)) k := by
    intro j hj
    have e := (run (k-(j+1)) (by omega)).symm
    rw [show k-(j+1)+1 = k-j by omega] at e
    exact e
  have eq := Tree.unique rev et (by simp [es])
  refine ⟨k,le,i,?_,last,?_⟩
  · by_cases short : k ≤ D m ν d
    · exact (eq short).1.ge
    · omega
  · intro short j hj
    have forced := (eq short).2 (k-j) (by omega)
    rw [show k-(k-j) = j by omega] at forced
    rw [tr _ hj,forced]
    rfl

theorem split_walk (h : Size m ν f d) {s : Tag m ν} (ne : t ≠ s)
    (w : Runs (Edge f d) π n) (start : π 0 = branch t (Tree.root d))
    (stop : π n = branch s (Tree.root d)) :
    ∃ a b c, ∃ i j : Fin ν, a+b+c = n ∧ D m ν d ≤ a ∧ D m ν d ≤ c ∧
      π a = grid (endpoint f t i) ∧ π (a+b) = grid (endpoint f s j) ∧
      Runs (Edge f d) (fun k => π (a+k)) b ∧
      (a ≤ D m ν d → ∀ k ≤ a, π k = route f t i (a-k)) ∧
      (c ≤ D m ν d → ∀ k ≤ c, π (n-k) = route f s j (c-k)) := by
  have end' : ∀ z, π n ≠ branch t z := by
    intro z eq
    exact ne (Site.branch.inj (eq.symm.trans stop)).1
  obtain ⟨a,ha,i,da,ea,ta⟩ := first_grid h w start end'
  have rev : Runs (Edge f d) (fun k => π (n-k)) (n-a) :=
    fun k hk => reverse_runs w k (by omega)
  have end'' : ∀ z, π (n-(n-a)) ≠ branch s z := by
    rw [show n-(n-a) = a by omega,ea]
    simp
  obtain ⟨c,hc,j,dc,ec,tc⟩ := first_grid h rev stop end''
  refine ⟨a,n-a-c,c,i,j,by omega,da,dc,ea,?_,?_,ta,tc⟩
  · rw [show a+(n-a-c) = n-c by omega]
    exact ec
  · intro k hk
    exact w (a+k) (by omega)

end OptimalInner.Attach

/-! A.9. Arbitrary walks between roots in the same block are rigid at
the minimum length. Every position, including both trees, is determined. -/
namespace OptimalInner.Attach
open Core Site Band

variable {m ν f d n : ℕ} {a : Idx m} {i j : Fin ν} {π : ℕ → Site m ν}

def src (a : Idx m) (i : Fin ν) : Tag m ν := (false,a,i)
def dst (a : Idx m) (j : Fin ν) : Tag m ν := (true,a,j)
def length (m ν f d : ℕ) := D m ν d + f + D m ν d

theorem core_route (h : Size m ν f d) (a : Idx m) (i j : Fin ν) :
    Travel (UnitStep m f) (endpoint f (src a i) j) (endpoint f (dst a j) i) f := by
  obtain ⟨-,-,w,g⟩ := matched_route a i j h.size
  exact ⟨_,rfl,rfl,fun k hk => ⟨g _ hk.le,g _ hk,w k hk⟩⟩

theorem realization (h : Size m ν f d) (a : Idx m) (i j : Fin ν) :
    Travel (Edge f d) (branch (src a i) (Tree.root d)) (branch (dst a j) (Tree.root d))
      (length m ν f d) := by
  have tr := Travel.map (grid (m := m) (ν := ν)) (grid_step (d := d)) (core_route h a i j)
  exact Travel.join (Travel.join (root_to_grid h (src a i) j) tr)
    (Travel.reverse (edge_reverse _ _) (root_to_grid h (dst a j) i))

theorem middle {x y : Fin ν} {σ : ℕ → Pt}
    (es : σ 0 = endpoint f (src a i) x) (et : σ n = endpoint f (dst a j) y)
    (run : Runs (UnitStep m f) σ n) (le : n ≤ f) :
    n = f ∧ x = j ∧ y = i ∧ ∀ k ≤ n, σ k = node a k (key i j) := by
  have h₁ : σ 0 ∈ rowSet (node a 0) i :=
    Finset.mem_image.mpr ⟨x,Finset.mem_univ _,es.symm⟩
  have h₂ : σ n ∈ colSet (node a f) j :=
    Finset.mem_image.mpr ⟨y,Finset.mem_univ _,et.symm⟩
  obtain ⟨rfl,forced⟩ := factor_shortest a i j h₁ h₂ (fun k hk => (run k hk).2.2) le
  have e₁ : key i x = key i j := node_inj a 0 (es.symm.trans (forced 0 (by omega)))
  have e₂ : key y j = key i j := node_inj a n (et.symm.trans (forced n le_rfl))
  exact ⟨rfl,(key_inj e₁).2,(key_inj e₂).1,forced⟩

theorem claim_A_9 (h : Size m ν f d)
    (w : Runs (Edge f d) π n) (start : π 0 = branch (src a i) (Tree.root d))
    (stop : π n = branch (dst a j) (Tree.root d)) (short : n ≤ length m ν f d) :
    n = length m ν f d ∧
    (∀ k ≤ D m ν d, π k = route f (src a i) j (D m ν d-k)) ∧
    (∀ k ≤ f, π (D m ν d+k) = grid (node a k (key i j))) ∧
    (∀ k ≤ D m ν d, π (n-k) = route f (dst a j) i (D m ν d-k)) := by
  obtain ⟨u,v,z,x,y,total,du,dz,eu,ez,run,tu,tz⟩ :=
    split_walk h (by simp [src,dst]) w start stop
  unfold length at *
  have bound : v ≤ f := by omega
  rcases project h run eu ez with ⟨b,hb,σ,es,et,walk⟩ | ⟨σ,es,et,walk,tr⟩
  · have := (middle es et walk (hb.le.trans bound)).1
    omega
  obtain ⟨ev,ex,ey,forced⟩ := middle es et walk bound
  have hu : u = D m ν d := by omega
  have hz : z = D m ν d := by omega
  subst u v z x y
  refine ⟨total.symm,tu le_rfl,?_,tz le_rfl⟩
  intro k hk
  exact (tr k hk).trans (congrArg grid (forced k hk))

theorem all_pairs (h : Size m ν f d) {s t : Tag m ν} (ne : s ≠ t) :
    (∀ n, Travel (Edge f d) (branch s (Tree.root d)) (branch t (Tree.root d)) n →
      2*D m ν d ≤ n) ∧
    ∃ n, Travel (Edge f d) (branch s (Tree.root d)) (branch t (Tree.root d)) n ∧
      (n : ℤ) ≤ 2*(D m ν d : ℤ) + 100*m*f + 1600*(m : ℤ)^2*f := by
  constructor
  · rintro n ⟨π,start,stop,w⟩
    obtain ⟨u,v,z,_,_,total,du,dz,-⟩ := split_walk h ne w start stop
    omega
  · let k : Fin ν := ⟨0,nu_pos h⟩
    have hp := endpoint_in h s k
    have hq := endpoint_in h t k
    have tr := Travel.map (grid (m := m) (ν := ν)) (grid_step (d := d)) (grid_path_exists hp hq)
    refine ⟨_,Travel.join (Travel.join (root_to_grid h s k) tr)
      (Travel.reverse (edge_reverse _ _) (root_to_grid h t k)),?_⟩
    have := diameter hp hq
    omega

end OptimalInner.Attach
