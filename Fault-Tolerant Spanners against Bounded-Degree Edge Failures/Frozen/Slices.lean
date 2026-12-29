prelude
import Moving
namespace Moving
open JointCover Fabric Host
variable {X V : Type} {q b C : Nat} {js : List (X × Nat)} {D : List X}
    {atV : Bool → X → V}

theorem portion {P : X → Bool} (xs : List X) (f : X → Nat) :
    mass (xs.filter P) f = mass xs (fun x => if P x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,mcons]
    split <;> simp [ih]

theorem sum_range (n i : Nat) (h : i < n) (x : Nat) :
    mass (List.range n) (fun r => if i = r then x else 0) = x := by
  apply Nat.le_antisymm
  · apply one_owner List.nodup_range (j := i)
    · intro r _; split <;> simp
    · intro r _ hr; simp [hr]
  · simpa using summand (List.mem_range.mpr h) (fun r => if i = r then x else 0)

variable [DecidableEq V]
theorem bounded_slice (hp : Palette.Proper atV js) (hb : 0 < b)
    (i : Nat) (s : Bool) (v : V) :
    mass (js.filter fun a => decide (a.2/b = i)) (fun a => hit v (atV s a.1)) ≤ b := by
  let cost := fun (r : Nat) (a : X × Nat) => hit (v,r+b*i) (atV s a.1,a.2)
  have hn : (js.map (fun a => (atV s a.1,a.2))).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (hp s)
    intro a z he eq
    exact he (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  rw [portion]
  calc
    _ ≤ mass js (fun a => mass (List.range b) (fun r => cost r a)) := by
      apply mono
      intro a _
      split
      next hi =>
        have he := of_decide_eq_true hi
        apply Nat.le_trans _ (summand (List.mem_range.mpr (Nat.mod_lt a.2 hb)) _)
        simp [cost,hit,← he,Nat.mod_add_div]
      next => exact Nat.zero_le _
    _ = mass (List.range b) (fun r => mass js (cost r)) := (swapMass _ _ cost).symm
    _ ≤ mass (List.range b) (fun _ => 1) := by
      apply mono
      intro r _
      have h := oneHit hn (v,r+b*i)
      rw [mapMass] at h
      exact h
    _ = b := by simp [mconst]

/-- Transfer any additive integral bound to demands with common denominator q.
Both outgoing and incoming loads are controlled. -/
theorem scale (atV : Bool → X → V) (hb : 0 < b)
    (hload : ∀ s v, mass D (fun x => hit v (atV s x)) ≤ q*b)
    (f : X → Nat) (small : ∀ l : List X, l ⊆ D →
      (∀ s v, mass l (fun x => hit v (atV s x)) ≤ b) → mass l f ≤ C) :
    mass D f ≤ q*C := by
  obtain ⟨js,hjs,hp,hr⟩ := Palette.color atV D hload
  let cost := fun (i : Nat) (a : X × Nat) => if a.2/b = i then f a.1 else 0
  calc
    _ = mass js (fun a => mass (List.range q) (fun i => cost i a)) := by
      rw [← hjs,mapMass]
      apply list_congr
      intro a ha
      exact (sum_range _ _ ((Nat.div_lt_iff_lt_mul hb).mpr (hr a ha)) _).symm
    _ = mass (List.range q) (fun i => mass js (cost i)) := (swapMass _ _ cost).symm
    _ ≤ mass (List.range q) (fun _ => C) := by
      apply mono
      intro i _
      let l := (js.filter fun a => decide (a.2/b = i)).map Prod.fst
      have sub : l ⊆ D := by
        intro x hx
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        exact hjs ▸ List.mem_map_of_mem (f := Prod.fst) (List.mem_filter.mp ha).1
      have hi : ∀ s v, mass l (fun x => hit v (atV s x)) ≤ b := by
        intro s v
        unfold l
        rw [mapMass]
        exact bounded_slice hp hb i s v
      have h := small l sub hi
      unfold l at h
      rw [mapMass,portion] at h
      simpa only [decide_eq_true_eq,cost] using h
    _ = q*C := by simp [mconst]
end Moving
