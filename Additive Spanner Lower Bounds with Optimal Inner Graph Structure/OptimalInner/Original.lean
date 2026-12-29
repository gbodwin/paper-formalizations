import OptimalInner.Marked
import OptimalInner.EveryVisit
import OptimalInner.Consequences

/-! Connect the comparison to the original path, before reduction. -/
namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe Move

variable {m ν f d ψ k b l n : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label} {s : Saved m ν} {g : Good m ν f d ψ a r c h}

theorem claim_7_15 (hp : p ∈ family a r (labels c h))
    (t : SectionsOf A g s p k b l n) {i : ℕ} (hi : i < b)
    (bad : ¬ready A d p (t.enter i)) :
    ∃ j < b, i = j+1 ∧ (step A t j).kind = .costly := by
  cases i with
  | zero => exact (bad (first_ready A hp t)).elim
  | succ j => exact ⟨j,by omega,rfl,(grade_spec _ _).1.mpr bad⟩

def Other (p : Label) (k : ℕ) (x y : Base m ν) :=
  ∀ i < k, ¬(x.1 = atV p (i+1) ∧ y.1 = atV p (i+1+1))

theorem other_changed (t : SectionsOf A g s p k b l n)
    (hit : ∃ i < b, Other p k (t.leave i) (t.enter (i+1))) : Changed A t := by
  rintro ⟨eq,path⟩
  obtain ⟨i,hi,bad⟩ := hit
  exact bad i (by omega) ⟨(flat A t i hi.le).symm.trans (path i hi.le),path (i+1) hi⟩

theorem price_unchanged (hp : p ∈ family a r (labels c h)) (le : k+1 ≤ steps a r p)
    (t : SectionsOf A g s p k b l n) (same : ¬ Changed A t) :
    k*(Attach.length m ν f d+ψ) ≤ n := by
  obtain ⟨rfl',path⟩ := not_not.mp same
  subst b
  exact (Nat.le_add_right _ _).trans (same_cost A g hp le t path)

/-- A specified whole crossing with arbitrary graph walks on either side. -/
def ContainsCross (g : Good m ν f d ψ a r c h) (p : Label) (k n : ℕ)
    (M : Base m ν → Base m ν → Prop) :=
  ∃ x y i j, Travel (graph A g).adj (.inl (enter A d p 1)) (.inl x) i ∧
    Cross (pipes A a r d g.pipe) x y ∧ M x y ∧
    Travel (graph A g).adj (.inl y) (.inl (enter A d p (k+1))) j ∧ i+ψ+j = n

theorem original_bound (hp : p ∈ family a r (labels c h)) (le : k+1 ≤ steps a r p)
    (hc : 128 ≤ c) (hk : ∃ u, k = 2*u)
    (small : 8*c^3*(Attach.length m ν f d : ℤ) ≤ ψ)
    {M : Base m ν → Base m ν → Prop}
    (path : ContainsCross A g p k n M)
    (test : ∀ x y, M x y → ¬ready A d p y ∨ Other p k x y) :
    (ψ:ℤ) ≤ 32*c^2*((n:ℤ)-k*(Attach.length m ν f d+ψ)) := by
  obtain ⟨x,y,i,j,pre,cross,mark,post,rfl⟩ := path
  let S := (graph A g).edges
  have all {u v : Base m ν} {z : ℕ} (w : Travel (graph A g).adj (.inl u) (.inl v) z) :
      Travel ((pipes A a r d g.pipe).Edge (Allowed A a r f d S)) (.inl u) (.inl v) z :=
    free_pipes A g (Travel.map (R := (graph A g).adj) id
      (fun _ _ e => ⟨e,((graph A g).pair).mpr e⟩) w)
  have result := marked_reduction (over A a r d g.pipe).unique
    (allowed_sym A S) (all pre) cross mark (all post)
  have stepUp {q : ℕ} (u : q ≤ i+ψ+j)
      (h : (ψ:ℤ) ≤ 32*c^2*((q:ℤ)-k*(Attach.length m ν f d+ψ))) :
      (ψ:ℤ) ≤ 32*c^2*(((i+ψ+j:ℕ):ℤ)-k*(Attach.length m ν f d+ψ)) := by
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (Int.ofNat_le.mpr u) _)
      (by nlinarith))
  rcases result with ⟨b',l',r',u,mrk⟩ | ⟨b',l',r',cost,plan⟩
  · obtain ⟨t,z,hz,hit⟩ := mrk.sections
    change r' ≤ i+ψ+j at u
    apply stepUp u
    rcases test _ _ hit with bad | diff
    · exact claim_7_17 (g := g) A hp t hc hk small (fun ok => bad (ok (z+1) hz))
    · exact lemma_7_19 (g := g) A hp t hc hk small (other_changed A t ⟨z,hz,diff⟩)
  · obtain ⟨t⟩ := pack plan
    change r'+2*ψ ≤ i+ψ+j at cost
    by_cases diff : Changed (g := g) (k := k) (p := p) A t
    · exact stepUp (by omega : r' ≤ i+ψ+j) (lemma_7_19 (g := g) A hp t hc hk small diff)
    have plain := price_unchanged (g := g) A hp le t diff
    have gap : k*(Attach.length m ν f d+ψ)+ψ ≤ i+ψ+j := by omega
    have gap' : (k:ℤ)*(Attach.length m ν f d+ψ)+ψ ≤ ((i+ψ+j : ℕ):ℤ) := by
      exact_mod_cast gap
    have diff' : (ψ:ℤ) ≤ ((i+ψ+j:ℕ):ℤ)-k*(Attach.length m ν f d+ψ) := by omega
    exact diff'.trans (le_mul_of_one_le_left ((Int.natCast_nonneg ψ).trans diff')
      (by nlinarith : 1 ≤ 32*c^2))

theorem original_7_17 (hp : p ∈ family a r (labels c h)) (le : k+1 ≤ steps a r p)
    (hc : 128 ≤ c) (hk : ∃ u, k = 2*u)
    (small : 8*c^3*(Attach.length m ν f d : ℤ) ≤ ψ)
    (path : ContainsCross A g p k n (fun _ y => ¬ready A d p y)) :
    (ψ:ℤ) ≤ 32*c^2*((n:ℤ)-k*(Attach.length m ν f d+ψ)) :=
  original_bound A hp le hc hk small path (fun _ _ hit => Or.inl hit)

def MissingArc (p : Label) (k : ℕ) (e : Arc) := ∀ i < k, e ≠ arc p (i+1)

theorem original_7_19 (hp : p ∈ family a r (labels c h)) (le : k+1 ≤ steps a r p)
    (hc : 128 ≤ c) (hk : ∃ u, k = 2*u)
    (small : 8*c^3*(Attach.length m ν f d : ℤ) ≤ ψ)
    (path : ContainsCross A g p k n (fun x y =>
      ∃ e ∈ arcs a r (labels c h), MissingArc p k e ∧
      ((x = send A d e ∧ y = receive A d e) ∨ (y = send A d e ∧ x = receive A d e)))) :
    (ψ:ℤ) ≤ 32*c^2*((n:ℤ)-k*(Attach.length m ν f d+ψ)) := by
  apply original_bound A hp le hc hk small path
  rintro x y ⟨e,he,new,orient⟩
  right
  intro i hi
  rintro ⟨hx,hy⟩
  have inj : Set.InjOn endpointsOf (arcs a r (labels c h) : Set Arc) :=
    Finset.card_image_iff.mp (count_undirected g.rp g.large g.dirs)
  apply new i hi
  apply inj he (arc_iff.mpr ⟨p,hp,i+1,by omega,rfl⟩)
  change endpointsOf e = ({atV p (i+1),atV p (i+1+1)} : Finset Vertex)
  rw [← hx,← hy]
  rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact Finset.pair_comm _ _

end OptimalInner.Obstacle
