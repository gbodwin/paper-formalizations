prelude
import Counter37
namespace Twin
open JointCover Host Fabric
variable {V E A : Type} {phys : E → V × V} {G : List E} {p : Word E} {x y v : V}

def sites (phys : E → V × V) (y : V) (p : Word E) :=
  p.map (fun b => (endpoint phys b).1) ++ [y]

theorem suffix (h : Walk phys G x y p) (hv : v ∈ sites phys y p) :
    ∃ r, r.Sublist p ∧ Walk phys G v y r := by
  induction h with
  | nil =>
    simp [sites] at hv
    subst v
    exact ⟨[],.refl _,.nil _⟩
  | @step b p y he ht ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨_,.refl _,.step he ht⟩
    obtain ⟨r,hs,hr⟩ := ih hv
    exact ⟨r,.cons b hs,hr⟩

theorem erase (h : Walk phys G x y p) :
    ∃ r, r.Sublist p ∧ Walk phys G x y r ∧ (sites phys y r).Nodup := by
  induction h with
  | nil => exact ⟨[],.refl _,.nil _,by simp [sites]⟩
  | @step b p y he ht ih =>
    obtain ⟨r,hr,hw,hd⟩ := ih
    by_cases hv : (endpoint phys b).1 ∈ sites phys y r
    · obtain ⟨q,hq,hv⟩ := suffix hw hv
      exact ⟨q,.cons b (hq.trans hr),hv,(hq.map _ |>.append (.refl [y])).nodup hd⟩
    · exact ⟨b::r,.cons_cons b hr,.step he hw,List.nodup_cons.mpr ⟨hv,hd⟩⟩

theorem distinct (h : (sites phys y p).Nodup) : p.Nodup := by
  induction p with
  | nil => exact .nil
  | cons b p ih =>
    obtain ⟨hx,hw⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_append_left _
      (List.mem_map.mpr ⟨b,hm,rfl⟩)),ih hw⟩

variable {xs : List A} {g : A → V × V} {D : A → Nat} {c L : Nat}
  {P : Twin.Plan A E} {r : Rate}

def Simple (g : A → V × V) (phys : E → V × V) (xs : List A) (P : Twin.Plan A E) :=
  ∀ k : Key A, k.1 ∈ xs → ∀ z ∈ P k, (sites phys (endpoint g k).2 z.2).Nodup

theorem subsequence {I : Type} {l t : List I} (h : l.Sublist t) (w : I → Nat) :
    mass l w ≤ mass t w := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [mcons];exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih => rw [mcons,mcons];exact Nat.add_le_add_left ih _

theorem simplify [DecidableEq A] [DecidableEq E] (h : Legal g phys xs G L P)
    (fit : Feasible xs G D c P r) :
    ∃ Q, Legal g phys xs G L Q ∧ Simple g phys xs Q ∧ Feasible xs G D c Q r ∧
      score xs Q = score xs P := by
  classical
  have ex (k : Key A) (z : Nat × Word E) : ∃ p, p.Sublist z.2 ∧
      (k.1 ∈ xs → z ∈ P k → Walk phys G (endpoint g k).1 (endpoint g k).2 p ∧
        (sites phys (endpoint g k).2 p).Nodup) := by
    by_cases hk : k.1 ∈ xs ∧ z ∈ P k
    · obtain ⟨p,hs,hu⟩ := erase (h k hk.1 z hk.2).1
      exact ⟨p,hs,fun _ _ => hu⟩
    · exact ⟨_,.refl _,fun ha hb => False.elim (hk ⟨ha,hb⟩)⟩
  obtain ⟨p,hp⟩ := Classical.skolem.mp (fun k => Classical.skolem.mp (ex k))
  let Q := fun k => (P k).map fun z => (z.1,p k z)
  refine ⟨Q,?_,?_,⟨fit.1,?_⟩,?_⟩
  · intro k hk z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact ⟨((hp k u).2 hk hu).1,Nat.le_trans (hp k u).1.length_le (h k hk u hu).2⟩
  · intro k hk z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact ((hp k u).2 hk hu).2
  · intro i hi
    apply Nat.le_trans _ (fit.2 i hi)
    apply Nat.mul_le_mul_left
    have one (k : Key A) :
        mass (Q k) (fun z => z.1 * mass (column k z.2) (hit i)) ≤
        mass (P k) (fun z => z.1 * mass (column k z.2) (hit i)) := by
      rw [mapMass]
      apply mono
      intro z _
      exact Nat.mul_le_mul_left _ (subsequence (.cons_cons _ ((hp k z).1.map _)) _)
    exact mono fun _ _ => Nat.add_le_add (one _) (one _)
  · simp only [score,Q,mapMass]
end Twin
