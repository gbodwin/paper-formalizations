prelude
import BinaryLaw
namespace Batch
open JointCover Fabric
variable {A V : Type} [DecidableEq V] {g : A → V × V} {xs : List A} {r D : Nat}

def bucket (xs : List A) (f : A → Nat) (i : Nat) := xs.filter fun x => decide (f x=i)
theorem total (v : V) (f : A → Nat) (k : Nat) :
    mass (List.range k) (fun i => load g (bucket xs f i) v) ≤ load g xs v := by
  simp only [load,bucket,Moving.portion]
  rw [swapMass (List.range k) xs (fun i x => if decide (f x=i) then incident g v x else 0)]
  apply mono
  intro x _
  apply one_owner List.nodup_range (j:=f x)
  · intro i _;split <;> omega
  · intro i _ h;simp [h]

theorem assign [DecidableEq A] (nd : xs.Nodup) (hl : ∀ v, load g xs v ≤ r*D) :
    ∃ f : A → Nat, (∀ a ∈ xs, f a ∈ List.range (2*r)) ∧
      ∀ i v, load g (bucket xs f i) v ≤ D := by
  induction xs with
  | nil => exact ⟨fun _ => 0,by simp,by simp [load,bucket]⟩
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nd
    have hb (v) : load g xs v ≤ r*D := Nat.le_trans (Nat.le_add_left _ _) (hl v)
    obtain ⟨f,hf,hcap⟩ := ih nd hb
    have hs (v) (h : (g a).1 = v ∨ (g a).2 = v) : load g xs v < r*D := by
      have := hl v
      simp only [load,mcons,incident,h,↓reduceIte] at this
      exact Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one,Nat.add_comm];exact this)
    let w := fun i => load g (bucket xs f i) (g a).1 + load g (bucket xs f i) (g a).2
    have hw : mass (List.range (2*r)) w < (List.range (2*r)).length*D := by
      rw [List.length_range,Nat.mul_assoc,Nat.two_mul (r*D)]
      unfold w;rw [mplus]
      exact Nat.add_lt_add (Nat.lt_of_le_of_lt (total _ _ _) (hs _ (.inl rfl)))
        (Nat.lt_of_le_of_lt (total _ _ _) (hs _ (.inr rfl)))
    obtain ⟨i,hi,hi'⟩ := small_choice hw
    let f' := fun x => if x = a then i else f x
    have agree (x) (hx : x ∈ xs) : f' x = f x := by
      have ne : x ≠ a := by intro h;subst x;contradiction
      simp [f',ne]
    refine ⟨f',?_,?_⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl | hx
      · simpa [f'] using hi
      · rw [agree x hx];exact hf x hx
    · intro j v
      have he : bucket xs f' j = bucket xs f j := by
        apply List.filter_congr
        intro x hx;rw [agree x hx]
      rw [bucket,List.filter_cons,show f' a = i by simp [f']]
      unfold bucket at he
      rw [he]
      by_cases hij : i=j
      · subst j
        rw [ite_eq_left (decide_eq_true rfl),load,mcons]
        have hh := hcap i v
        unfold w at hi'
        by_cases hv : (g a).1=v ∨ (g a).2=v
        · rw [show incident g v a = 1 by simp [incident,hv],Nat.add_comm]
          rcases hv with hv|hv <;> subst v
          · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi'
          · exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hi'
        · rw [show incident g v a = 0 by simp [incident,hv],Nat.zero_add]
          exact hh
      · rw [ite_eq_right (by simp [hij])];exact hcap j v
end Batch
