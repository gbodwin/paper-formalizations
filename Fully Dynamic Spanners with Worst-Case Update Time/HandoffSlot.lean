import Regroup
namespace DynamicSpanners.Regroup.Link
open Finset
variable {V : Type*} [LinearOrder V]
abbrev Slots (V : Type*) := ℕ → Finset V
abbrev Move (V : Type*) := ℕ × V

def flip {A : Type*} [DecidableEq A] (X : Finset A) (x : A) :=
  if x ∈ X then X.erase x else insert x X

theorem flip_mem {A : Type*} [DecidableEq A] (X : Finset A) (x y : A) :
    y ∈ flip X x ↔ (y = x ∧ x ∉ X) ∨ (y ≠ x ∧ y ∈ X) := by
  unfold flip; split <;> simp_all; grind

theorem undo {A : Type*} [DecidableEq A] {X : Finset A} {x : A} (n : x ∉ X) :
    flip (insert x X) x = X := by simp [flip,n]

def run (U : Slots V) (p : Move V) := Function.update U p.1 (flip (U p.1) p.2)
def load (K : ℕ) (f : ℕ → V) (m : ℕ) := fun j => blockAt K f m j

def Safe (K : ℕ) (U : Slots V) : List (Move V) → Prop
  | [] => True
  | p::ps => (U p.1).card ≤ K ∧ ((run U p) p.1).card ≤ K ∧ Safe K (run U p) ps

def locate (f : ℕ → V) (m : ℕ) (x : V) :=
  ((List.range m).find? (fun i => decide (f i=x))).getD m

theorem found {x : V} {X : Finset V} {f : ℕ → V} (ok : Exact f X) (mem : x ∈ X) :
    locate f X.card x < X.card ∧ f (locate f X.card x) = x := by
  obtain ⟨i,a,e⟩ := ok.2.1 _ mem
  unfold locate
  cases h : (List.range X.card).find? (fun j => decide (f j=x)) with
  | none =>
    have t := List.find?_eq_none.mp h i (List.mem_range.mpr a)
    simp [e] at t
  | some j =>
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),by have z := List.find?_some h; simpa using z⟩

theorem absent {f : ℕ → V} {X : Finset V} (ok : Exact f X)
    {m : ℕ} (eq : X.card=m+1) (K j : ℕ) : f m ∉ blockAt K f m j := by
  intro h
  obtain ⟨i,a,e⟩ := mem_image.mp h
  have lt := mem_range.mp (mem_filter.mp a).1
  exact lt.ne (ok.2.2 i (by omega) m (by omega) e)

theorem last {f : ℕ → V} {X : Finset V} (ok : Exact f X)
    {m : ℕ} (eq : X.card=m+1) (K : ℕ) :
    run (load K f (m+1)) (m/K,f m) = load K f m := by
  funext j
  by_cases h : m/K=j
  · subst j
    simp [run,load,removeLast,flip,absent ok eq]
  · simp [run,load,removeLast,h,Ne.symm h]

theorem swap {f : ℕ → V} {X : Finset V} (ok : Exact f X)
    {m i : ℕ} (eq : X.card=m+1) (lt : i < m) (K : ℕ) :
    run (run (load K f m) (i/K,f i)) (i/K,f m) = load K (pull f i (m+1)) m := by
  funext j
  let H := (((range m).erase i).filter fun t => t/K = j).image f
  have n : f i ∉ H := by
    intro a
    obtain ⟨k,b,e⟩ := mem_image.mp a
    obtain ⟨ne,p⟩ := mem_erase.mp (mem_filter.mp b).1
    have := mem_range.mp p
    exact ne (ok.2.2 _ (by omega) _ (by omega) e)
  have q : f m ∉ H := fun h => absent ok eq K j (image_mono f
    (filter_subset_filter _ (erase_subset ..)) h)
  obtain ⟨a,b⟩ := moveAtom f lt.le K j
  change blockAt K f m j = (if i<m ∧ i/K=j then insert (f i) H else H) at a
  change blockAt K (pull f i (m+1)) m j = (if i<m ∧ i/K=j then insert (f m) H else H) at b
  by_cases e : j=i/K
  · subst j
    simp [run,load,a,b,lt,undo n,show flip H (f m) = insert (f m) H by simp [flip,q]]
  · simp [run,load,e,a,b,Ne.symm e]

def takeOut (K : ℕ) (f : ℕ → V) (m i : ℕ) : List (Move V) :=
  (m/K,f m) :: if i<m then [(i/K,f i),(i/K,f m)] else []

theorem remove_ok {f : ℕ → V} {X : Finset V} (ok : Exact f X)
    {m i : ℕ} (eq : X.card=m+1) (lt : i < X.card) {K : ℕ} (kp : 0<K) :
    let ps := takeOut K f m i
    Safe K (load K f (m+1)) ps ∧
    ps.foldl run (load K f (m+1)) = load K (pull f i (m+1)) m := by
  dsimp only [takeOut]
  rw [Safe,List.foldl_cons,last ok eq]
  refine ⟨⟨bounded kp ..,bounded kp ..,?_⟩,?_⟩
  · split
    next h =>
      have b : (run (load K f m) (i/K,f i) (i/K)).card ≤ K := by
        have a : f i ∈ blockAt K f m (i/K) := mem_image.mpr ⟨i,
          mem_filter.mpr ⟨mem_range.mpr h,rfl⟩,rfl⟩
        simp only [run,load,Function.update_self,flip,a,ite_true]
        exact (card_le_card (erase_subset ..)).trans (bounded kp ..)
      rw [Safe,Safe,swap ok eq h]
      exact ⟨bounded kp ..,b,b,bounded kp ..,trivial⟩
    next => trivial
  · split
    next h => exact swap ok eq h K
    next h =>
      have e : i=m := by omega
      subst i
      simp [pull]

end DynamicSpanners.Regroup.Link
