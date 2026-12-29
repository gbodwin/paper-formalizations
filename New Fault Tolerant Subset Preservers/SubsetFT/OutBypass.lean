import SubsetFT.OutModel
namespace SubsetFT.Outgoing
open Rect Unlabelled Directed
variable {n d m : Nat} {G H : Rel n} {u v r s x t : Fin n} {R S U : Hit.V n}

/-- The intact shortcut uses vertex 1. Its failure leaves the long
chain 0,2,3,...,d. Vertices with labels above d are isolated. -/
def graph (d : Nat) (n : Nat) : Rel n :=
  fun u v => v.val ≤ d ∧ ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
    (u.val = 1 ∧ 4 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val = u.val+1))

theorem forward (d n : Nat) : Forward (graph d n) := by
  intro i j h
  unfold graph at h
  omega

theorem acyclic (d n : Nat) : DAG (graph d n) := by
  rintro i j e ⟨_,q⟩
  exact Nat.not_le_of_gt (forward d n e) (increasing (forward d n) q)

theorem two (hs : s.val = 0) (hx : x.val = 1) (hd : 4 ≤ d)
    (hv : 4 ≤ v.val) (le : v.val ≤ d) :
    Best (graph d n) (unit n) s v 2 := by
  refine ⟨.step (.step .nil (v := x) (by unfold graph;omega)) (by unfold graph;omega),?_⟩
  intro _ p
  cases p with
  | nil => omega
  | @step i _ a q e =>
    change 2 ≤ a+1
    cases q with
    | nil => unfold graph at e;omega
    | step => simp [unit]

theorem shortFrom (hs : s.val = 0) (hx : x.val = 1) (hd : 4 ≤ d)
    (hr : r = s ∨ d ≤ r.val) {a} (b : Best (graph d n) (unit n) r v a) : a ≤ 2 := by
  have q := b.1
  cases q with
  | nil => exact Nat.zero_le _
  | @step i _ l p e =>
    have hi := increasing (forward d n) p
    have iv := forward d n e
    have le := e.1
    have rs : r = s := by rcases hr with g|g;exact g;omega
    subst r
    by_cases large : 4 ≤ v.val
    · exact b.2 (two hs hx hd large le).1
    have low : i.val ≤ 2 := by omega
    have z : Within (graph d n) (unit n) s i 1 := by
      by_cases eq : s = i
      · subst i;exact ⟨0,.nil,by decide⟩
      exact ⟨1,.step .nil (by unfold graph;omega),Nat.le_refl _⟩
    obtain ⟨_,w,k⟩ := z
    exact Nat.le_trans (b.2 (.step w e)) (Nat.add_le_add_right k 1)

theorem absent (hs : s.val = 0) (hx : x.val = 1) (hd : 4 ≤ d)
    (roots : ∀ r, r ∈ U → r = s ∨ d ≤ r.val)
    (hu : 3 ≤ u.val) (hv : v.val = u.val+1) :
    ¬allOut (graph d n) U u v := by
  rintro ⟨e,r,hr,a,p,b⟩
  have k := shortFrom hs hx hd (roots _ hr) b
  have := increasing (forward d n) p
  have := e.1
  have rs : r = s := by rcases roots _ hr with g|g;exact g;omega
  subst r
  cases p with
  | nil => omega
  | step q g =>
    cases q with
    | nil => unfold graph at g;omega
    | step => simp [unit] at k
end SubsetFT.Outgoing
