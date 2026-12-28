import RestorableShortestPaths.CoreAcknowledge

/-!
# Recovering the address-space size

In the dense identifier convention, processors need no initial value
of n. The initial acceptance loop can be stopped at its first success.
Then flooding the largest identifier gives n. A received identifier is
decoded from the packet length and payload alone.
-/

namespace RestorableShortestPaths.Distributed.Discovery

open Local Binary
open RestorableShortestPaths.Label (readID readID_code)

variable {n i D k z : Nat} {G : Graph (Fin n)} {P : Neighbors n} {o x y : Fin n}

def num (z : Nat) : Bits := vertexCode (⟨z,Nat.lt_log2_self⟩ : Fin (2^(z.log2+1)))

def unpack (b : Bits) : Nat :=
  ((readID (2^(b.length-1)) b).map Fin.val).getD 0

theorem unpack_num (z : Nat) : unpack (num z) = z := by
  have hl : (num z).length = z.log2+1+1 := by rw [num,vertex_width,Nat.log2_two_pow]
  rw [unpack,hl,Nat.add_sub_cancel,num,readID_code]
  rfl

theorem num_width (hn : 2 ≤ n) (hz : z < n) : (num z).length ≤ 3*n.log2 := by
  have h : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  have hl : z.log2 ≤ n.log2 := by
    by_cases he : z = 0
    · simp [he]
    exact Nat.le_of_lt_succ ((Nat.log2_lt he).mpr (hz.trans Nat.lt_log2_self))
  rw [num,vertex_width,Nat.log2_two_pow]
  omega

def spread (P : Neighbors n) : Nat → Fin n → Nat
  | 0 => fun x => x.val
  | i+1 => fun x => max (spread P i x)
    ((P x).toFinset.sup fun y => unpack (num (spread P i y)))

theorem spread_small (P : Neighbors n) (i : Nat) (x : Fin n) : spread P i x < n := by
  induction i generalizing x with
  | zero => exact x.isLt
  | succ i ih =>
    rw [spread,max_lt_iff]
    refine ⟨ih _,?_⟩
    have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
    refine lt_of_le_of_lt (b := n-1) (Finset.sup_le ?_) (by omega)
    intro y _
    rw [unpack_num]
    have := ih y
    omega

theorem spread_ge (h : Input G P) {p : Route (Fin n)}
    (hw : Walk G x y p) (hk : p.length ≤ k) : y.val ≤ spread P k x := by
  induction k generalizing x p with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    obtain rfl := hw.nil_eq
    exact Nat.le_refl _
  | succ k ih =>
    rw [spread]
    cases hw with
    | nil => exact le_max_of_le_left (ih (.nil _) (by simp))
    | @cons _ v _ _ ha hw =>
      apply le_max_of_le_right
      have hv := Finset.le_sup (f := fun z => unpack (num (spread P k z)))
        (List.mem_toFinset.mpr ((h _ v).mpr ha))
      rw [unpack_num] at hv
      exact (ih hw (by simpa using hk)).trans hv

theorem learned (h : Input G P) (hc : Connected G) (hd : Diameter G D) (x : Fin n) :
    spread P D x + 1 = n := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  obtain ⟨p,hp,hl⟩ := hd _ _ (hc x ⟨n-1,by omega⟩)
  have h₁ : n-1 ≤ spread P D x := spread_ge h hp hl
  have h₂ := spread_small P D x
  omega

theorem watch_stop {p : Nat → Bool} (h : watch p k = some i) :
    watch p i = some i ∧ ∀ j < i, watch p j = none := by
  induction k with
  | zero =>
    simp only [watch] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨by simp_all [watch],by omega⟩
    · contradiction
  | succ k ih =>
    cases hw : watch p k with
    | some l =>
      have hl : l = i := by simpa [watch,hw] using h
      exact ih (hl ▸ hw)
    | none =>
      rw [watch,hw] at h
      simp only at h
      split at h
      · obtain rfl := Option.some.inj h
        refine ⟨by simp_all [watch],?_⟩
        intro j hj
        by_contra h'
        obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp h'
        have hprop : ∀ k', j ≤ k' → watch p k' = some l := by
          intro k' hk'
          induction k',hk' using Nat.le_induction with
          | base => exact hl
          | succ k' _ ih' => simp [watch,ih']
        have hn := hw.symm.trans (hprop k (by omega))
        contradiction
      · contradiction

structure Census (G : Graph (Fin n)) (P : Neighbors n) (o : Fin n) (D i : Nat)
    : Prop extends Bounds G P o D i where
  stop : ∀ x, watch (fun j => accept P o (2^j) x) i = some i ∧
    ∀ j < i, watch (fun t => accept P o (2^t) x) j = none
  number : ∀ x, spread P (2*2^i) x + 1 = n
  width : ∀ x k, (num (spread P k x)).length ≤ 3*n.log2

theorem census (h : Input G P) (hc : Connected G) (hd : Diameter G D)
    (hn : 2 ≤ n) (o : Fin n) : ∃ i, Census G P o D i := by
  obtain ⟨i,hi⟩ := discover h hc hd o
  exact ⟨i,hi,fun x => watch_stop (hi.accepted x), learned h hc hi.bound,
    fun x k => num_width hn (spread_small P k x)⟩

end RestorableShortestPaths.Distributed.Discovery
