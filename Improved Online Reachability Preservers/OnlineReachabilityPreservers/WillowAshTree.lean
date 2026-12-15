import OnlineReachabilityPreservers.WillowAshLayers

/-! Grow any finite rooted tree on a single row, with distinct scores and protected earlier vertices. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
variable {h d : ℕ} {f : Score n p} {S : Finset (Cell n p)}

theorem shift (src : Family n p) (W h : ℕ) (f : Score n p) (S : Finset (Cell n p)) (d : ℕ) :
    layers src W h f S (d+1) = layers src W h f (step src W h f S) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [layers,ih]; rfl

theorem grow (s : Sound src) (q : Window src (view src S) W f)
    (root : (i,z) ∈ layers src W h f S d) (budget : d ≤ h)
    (P : ℕ → ℕ) (earlier : ∀ j < d, P j ≤ j)
    (C : ℕ → Finset (Fin p)) (small : ∀ j < d, (C j).card ≤ h) :
    Tree src W f S i z d P C := by
  induction d generalizing S with
  | zero => exact ⟨fun _ => z,rfl,fun _ _ => root,by simp,by simp⟩
  | succ d ih =>
    rw [shift] at root
    let U := step src W h f S
    have sub : U ⊆ S := filter_subset _ _
    obtain ⟨g,start,on,diff,edges⟩ := ih (q.down s sub) root (by omega)
      (fun j l => earlier j (by omega)) (fun j l => small j (by omega))
    have pd := earlier d (by omega)
    let A := (range (d+1)).image (fun j => f i (g j))
    let B := (range (d+1)).image g
    have le : (range (d+1)).card ≤ h := by simpa using budget
    let v : Cell n p := (i,g (P d))
    have st : Strong src W h f S v := (mem_filter.mp (on (P d) pd)).2
    obtain ⟨x,hit,fresh,e⟩ := choose_next s q st A (card_image_le.trans le)
      B (card_image_le.trans le) (C d) (small d (by omega))
    let a (j : ℕ) := if j ≤ d then g j else x
    have old (j : ℕ) (l : j ≤ d) : a j = g j := by simp [a,l]
    have last : a (d+1) = x := by simp [a]
    refine ⟨a,(old 0 (by omega)).trans start,?_,?_,?_⟩
    · intro j l
      rcases eq_or_lt_of_le l with rfl|lt
      · rwa [last]
      rw [old j (by omega)]
      exact sub (on j (by omega))
    · intro j l k lk
      rw [old k (by omega)]
      by_cases eq : j = d
      · subst j
        rw [last]
        exact fun u => fresh (mem_image.mpr ⟨k,mem_range.mpr (by omega),u⟩)
      rw [old _ (by omega)]
      exact diff j (by omega) k lk
    intro j l
    rw [old _ ((earlier j l).trans (by omega))]
    by_cases eq : j = d
    · subst j
      rw [last]
      refine ⟨_,fun u hu => (avoidance hu).1,?_,e⟩
      intro k lk ne u hu
      rw [old k lk]
      rcases (avoidance hu).2 with same|off
      · intro id
        have bad : f i (g (P d)) = f i (g k) := congrArg (f i) (same.symm.trans id)
        rcases lt_or_gt_of_ne ne with lt|gt
        · obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show P d ≠ 0 by omega)
          rw [eq] at bad
          exact diff m (by omega) k (by omega) bad.symm
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        exact diff m (by omega) (P d) (by omega) bad
      exact fun id => off (mem_image.mpr ⟨k,mem_range.mpr (by omega),id.symm⟩)
    rw [old (j+1) (by omega)]
    obtain ⟨T,part,avoid,nest⟩ := edges j (by omega)
    refine ⟨T,?_,?_,nest⟩
    · intro u hu
      obtain ⟨m,ok⟩ := mem_filter.mp (part hu)
      exact mem_filter.mpr ⟨sub m,ok⟩
    intro k lk
    rw [old k (by omega)]
    exact avoid k lk

end OnlineReachabilityPreservers.Ash
