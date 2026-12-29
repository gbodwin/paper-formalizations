import OptimalInner.Obstacle
import Mathlib.Algebra.BigOperators.Fin

/-! Private grid steps as actual unordered edges in the obstacle product.
Their pricing does not depend on whether any pipe edges are present. -/
namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe

variable {m ν f d ψ k : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label}

abbrev Saved (m ν : ℕ) := Finset (Finset (Point (Base m ν)))

def place (v : Vertex) (z : Attach.Site m ν) : Point (Base m ν) := .inl (v,z)

def privateEdge (p : Label) (i : Fin k) (j : Fin f) : Finset (Point (Base m ν)) :=
  (Attach.corePair (visit A p (i.val+1),j)).image (place (atV p (i.val+1)))

theorem placed_inj {S T : Finset (Attach.Site m ν)} {v u : Vertex} (hs : S.Nonempty)
    (eq : S.image (place v) = T.image (place u)) : v = u ∧ S = T := by
  obtain ⟨x,hx⟩ := hs
  have mem : place v x ∈ T.image (place u) := eq ▸ Finset.mem_image_of_mem _ hx
  obtain ⟨y,-,e⟩ := Finset.mem_image.mp mem
  have hv : v = u := (Prod.mk.inj (Sum.inl.inj e)).1.symm
  subst u
  refine ⟨rfl,?_⟩
  have iff (M : Finset (Attach.Site m ν)) (z : Attach.Site m ν) :
      place v z ∈ M.image (place v) ↔ z ∈ M := by simp [place]
  ext z
  rw [← iff S,← iff T,eq]

theorem private_product (g : Good m ν f d ψ a r c h) :
    Private (family a r (labels c h)) (privateEdge (k := k) (f := f) A) := by
  intro p hp q hq i j l t eq
  have ne : (Attach.corePair (visit A p (i.val+1),j)).Nonempty := by
    simp [Attach.corePair,Attach.asGrid,Core.edge]
  obtain ⟨ep,es⟩ := placed_inj ne eq
  obtain ⟨ev,ej⟩ := Prod.mk.inj (Attach.core_inj es)
  obtain ⟨ed,ei⟩ := visit_inj A g.cp g.hp g.rad g.large hp hq ep ev
  exact ⟨ed,Fin.ext (Nat.succ.inj ei),ej⟩

def Allowed (a r : ℤ) (f d : ℕ) (s : Saved m ν) (u v : Base m ν) :=
  Pruned A a r f d u v ∧ ({Sum.inl u,Sum.inl v} : Finset (Point (Base m ν))) ∈ s

theorem allowed_sym (s : Saved m ν) (u v : Base m ν) (e : Allowed A a r f d s u v) :
    Allowed A a r f d s v u :=
  ⟨pruned_symm A e.1,by rw [Finset.pair_comm]; exact e.2⟩

def Restricted (f d : ℕ) (s : Saved m ν) (v : Vertex) (x y : Attach.Site m ν) :=
  Attach.Edge f d x y ∧ ({place v x,place v y} : Finset (Point (Base m ν))) ∈ s

theorem localize (g : Good m ν f d ψ a r c h) {s : Saved m ν}
    {n : ℕ} {x y : Base m ν} (w : Travel (Allowed A a r f d s) x y n) :
    Travel (Restricted f d s x.1) x.2 y.2 n := by
  obtain ⟨π,es,et,run⟩ := w
  have fixed (i : ℕ) (hi : i ≤ n) : (π i).1 = x.1 := by
    induction i with
    | zero => rw [es]
    | succ i ih =>
      exact (pruned_info A g.rp g.large g.dirs (run i hi).1).1.symm.trans (ih (by omega))
  refine ⟨fun i => (π i).2,congrArg Prod.snd es,congrArg Prod.snd et,?_⟩
  intro i hi
  obtain ⟨e,mem⟩ := run i hi
  refine ⟨(pruned_info A g.rp g.large g.dirs e).2.2,?_⟩
  have e₁ : place x.1 (π i).2 = Sum.inl (π i) := by rw [← fixed i hi.le]; rfl
  have e₂ : place x.1 (π (i+1)).2 = Sum.inl (π (i+1)) := by rw [← fixed (i+1) hi]; rfl
  rw [e₁,e₂]
  exact mem

theorem price_missing (g : Good m ν f d ψ a r c h) {s : Saved m ν}
    (hd : p ∈ family a r (labels c h)) {n : ℕ} {i : Fin k}
    (w : Travel (Allowed A a r f d s) (enter A d p (i.val+1)) (leave A d p (i.val+1)) n)
    (lost : i ∈ broken s (privateEdge (f := f) A) p) :
    Attach.length m ν f d + 1 ≤ n := by
  simp only [broken, Finset.mem_filter] at lost
  obtain ⟨j,miss⟩ := lost.2
  obtain ⟨π,es,et,run⟩ := localize A g w
  obtain ⟨u,v⟩ := aligned A hd d (i.val+1)
  apply Attach.detour g.inner (fun _ _ h => h.1) run (es.trans u) (et.trans v) j
  intro x y eq r
  apply miss
  unfold privateEdge
  rw [← eq,Finset.image_insert,Finset.image_singleton]
  exact r.2

end OptimalInner.Obstacle

namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe
variable {m ν f d ψ k l n : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label} {s : Saved m ν}

theorem price (g : Good m ν f d ψ a r c h) (hd : p ∈ family a r (labels c h)) {i : ℕ}
    (w : Travel (Allowed A a r f d s) (enter A d p i) (leave A d p i) n) :
    Attach.length m ν f d ≤ n := by
  obtain ⟨π,es,et,run⟩ := localize A g w
  obtain ⟨u,v⟩ := aligned A hd d i
  by_cases short : n ≤ Attach.length m ν f d
  · exact (Attach.claim_A_9 g.inner (fun i hi => (run i hi).1)
      (es.trans u) (et.trans v) short).1.ge
  · omega

abbrev SectionsOf (g : Good m ν f d ψ a r c h) (s : Saved m ν) (p : Label) (k b l n : ℕ) :=
  Sections (pipes A a r d g.pipe) (Allowed A a r f d s)
    (enter A d p 1) (enter A d p (k+1)) b l n

theorem exact_crossings (g : Good m ν f d ψ a r c h)
    (hd : p ∈ family a r (labels c h)) (le : k+1 ≤ steps a r p)
    (t : SectionsOf A g s p k k l n)
    (onPath : ∀ i ≤ k, (t.enter i).1 = atV p (i+1)) :
    ∀ i < k, t.enter i = enter A d p (i+1) ∧ t.leave i = leave A d p (i+1) := by
  have copyEq (i : ℕ) (hi : i < k) :
      t.leave i = leave A d p (i+1) ∧ t.enter (i+1) = enter A d p (i+1+1) := by
    have flat : (t.enter i).1 = (t.leave i).1 := Over.flat
      (π := Prod.fst) (fun _ _ e => (pruned_info A g.rp g.large g.dirs e.1).1)
      (t.inner i hi.le)
    rw [enter_eq A d p (i+1)]
    exact (over A a r d g.pipe).recover g.rp g.large g.dirs (t.cross i hi)
      (e := arc p (i+1)) (arc_iff.mpr ⟨p,hd,i+1,by omega,rfl⟩)
      (flat.symm.trans (onPath i hi.le)) (onPath (i+1) hi)
  intro i hi
  refine ⟨?_,(copyEq i hi).1⟩
  cases i with
  | zero => exact t.first
  | succ i => exact (copyEq i (by omega)).2

theorem same_cost (g : Good m ν f d ψ a r c h)
    (hd : p ∈ family a r (labels c h)) (le : k+1 ≤ steps a r p)
    (t : SectionsOf A g s p k k l n)
    (onPath : ∀ i ≤ k, (t.enter i).1 = atV p (i+1)) :
    k*(Attach.length m ν f d+ψ)+(broken s (privateEdge (k := k) (f := f) A) p).card ≤ n := by
  classical
  let lost := broken s (privateEdge (k := k) (f := f) A) p
  have each (i : Fin k) :
      Attach.length m ν f d + (if i ∈ lost then 1 else 0) ≤ t.price i.val := by
    obtain ⟨u,v⟩ := exact_crossings A g hd le t onPath i.val i.isLt
    have w := t.inner i.val i.isLt.le
    rw [u,v] at w
    split
    · next h => exact price_missing A g hd w h
    · exact price A g hd w
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at total
  have filt : Finset.univ.filter (fun i => i ∈ lost) = lost := by ext; simp
  rw [filt,Fin.sum_univ_eq_sum_range t.price k] at total
  simp at total
  have cost := t.length
  rw [Finset.sum_range_succ] at cost
  change ψ*k + ((∑ i ∈ Finset.range k,t.price i)+t.price k) = n at cost
  change k*(Attach.length m ν f d+ψ)+lost.card ≤ n
  linarith only [cost,total,Nat.zero_le (t.price k)]

end OptimalInner.Obstacle
