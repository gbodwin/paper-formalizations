import RestorableShortestPaths.CoreFlood

/-!
# Election without prior knowledge of n, D or the identifier width

All processors stop after the same trial. The successful radius bounds
the eccentricity of the elected processor. Its numeric identifier is the
only election result sent to the tree construction, along with the radius.
-/

namespace RestorableShortestPaths.Distributed.Discovery

open Local

variable {n i D w R : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {ids : Fin n → Nat} {o : Fin n}

theorem diameter_positive (hc : Connected G) (hd : Diameter G D) (hn : 2 ≤ n) :
    0 < D := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  obtain ⟨p,hp,hl⟩ := hd _ _ (hc x y)
  have hne : x ≠ y := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  have h : p ≠ [] := fun he => hne (Walk.nil_eq (he ▸ hp))
  exact (List.length_pos_iff.mpr h).trans_le hl

theorem unanimous_large (hp : Input G P) (hc : Connected G) (hd : Diameter G D)
    (hl : D ≤ R) (ids : Fin n → Nat) : Unanimous P ids R := by
  have hh (x y : Fin n) : flood P ids R y ≤ flood P ids R x := by
    obtain ⟨z,_,_,_,he⟩ := flood_origin hp ids R y
    obtain ⟨p,hp',hk⟩ := hd _ _ (hc x z)
    rw [he]
    exact flood_ge hp ids hp' (hk.trans hl)
  exact fun x y => Nat.le_antisymm (hh y x) (hh x y)

structure Elected (G : Graph (Fin n)) (P : Neighbors n) (ids : Fin n → Nat)
    (D w i : Nat) (o : Fin n) : Prop where
  stop : ∀ x, watch (fun j => approve P ids (2^j) x) i = some i ∧
    ∀ j < i, watch (fun t => approve P ids (2^t) x) j = none
  chosen : ∀ x, flood P ids (2^i) x = ids o
  reached : Within G o (2^i)
  bound : Diameter G (2*2^i)
  size : 2^i ≤ 2*D
  rounds : expense i ≤ 16*D
  width : ∀ x k, (num (flood P ids k x)).length ≤ w+1

theorem elect (hp : Input G P) (hc : Connected G) (hd : Diameter G D) (hn : 2 ≤ n)
    (hi : Function.Injective ids) (hw : ∀ x, ids x < 2^w) (hw' : 0 < w) :
    ∃ i o, Elected G P ids D w i o := by
  classical
  have hD := unanimous_large hp hc hd (Nat.le_of_lt Nat.lt_log2_self) ids
  have he : ∃ j, Unanimous P ids (2^j) := ⟨_,hD⟩
  let i := Nat.find he
  have hh : Unanimous P ids (2^i) := Nat.find_spec he
  obtain ⟨o,_,_,_,ho⟩ := flood_origin hp ids (2^i) ⟨0,by omega⟩
  have hall : ∀ x, flood P ids (2^i) x = ids o := fun x => (hh x _).trans ho
  have hr : Within G o (2^i) := by
    intro y
    obtain ⟨z,_,hp',hl,hz⟩ := flood_origin hp ids (2^i) y
    obtain rfl := hi (hz.symm.trans (hall y))
    exact ⟨_,hp',hl⟩
  have h₁ : i ≤ D.log2+1 := Nat.find_min' he hD
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) h₁
  rw [Nat.pow_succ] at h₂
  have h₃ := Nat.log2_self_le (diameter_positive hc hd hn).ne'
  have h₄ := expense_le i
  refine ⟨i,o,?_,hall,hr,hr.diameter,by omega,by omega,fun x k => flood_short hp hw hw' k x⟩
  intro x
  apply watch_stop (k := i)
  apply watch_first _ (Nat.le_refl _) ((approve_iff hp hc hi _ _).mpr hh)
  intro j hj he'
  exact Nat.find_min he hj ((approve_iff hp hc hi _ _).mp he')

end RestorableShortestPaths.Distributed.Discovery
