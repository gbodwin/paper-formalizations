import RestorableShortestPaths.CoreCensus

/-!
# Flooding arbitrary distinct identifiers

No address need be zero and no size bound is used by the local steps.
A processor sends its largest identifier so far to each neighbor.
At the end of a trial, processors compare their results with neighbors.
A mismatch anywhere is within 2R of every processor, since each processor
is within R of the unique owner of its local maximum and each constant
region has a boundary.
-/

namespace RestorableShortestPaths.Distributed.Discovery

open Local

variable {n i D k w R : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {ids : Fin n → Nat} {o x y : Fin n}

def flood (P : Neighbors n) (ids : Fin n → Nat) : Nat → Fin n → Nat
  | 0 => ids
  | i+1 => fun x => (insert x (P x).toFinset).sup fun y => unpack (num (flood P ids i y))

theorem flood_origin (hp : Input G P) (ids : Fin n → Nat) (R : Nat) (x : Fin n) :
    ∃ y p, Walk G x y p ∧ p.length ≤ R ∧ flood P ids R x = ids y := by
  induction R generalizing x with
  | zero => exact ⟨_,_,.nil _,by simp,rfl⟩
  | succ R ih =>
    obtain ⟨z,hz,he⟩ := Finset.exists_mem_eq_sup (insert x (P x).toFinset)
      ⟨x,Finset.mem_insert_self ..⟩ (fun y => unpack (num (flood P ids R y)))
    obtain ⟨y,p,hh,hl,hy⟩ := ih z
    have hv : flood P ids (R+1) x = ids y := he.trans ((unpack_num _).trans hy)
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨_,_,hh,by omega,hv⟩
    · exact ⟨_,_,.cons ((hp _ _).mp (List.mem_toFinset.mp hz)) hh,by simp [hl],hv⟩

theorem flood_ge (hp : Input G P) (ids : Fin n → Nat) {p : Route (Fin n)}
    (hw : Walk G x y p) (hk : p.length ≤ k) : ids y ≤ flood P ids k x := by
  induction k generalizing x p with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    obtain rfl := hw.nil_eq
    exact Nat.le_refl _
  | succ k ih =>
    have hh (z : Fin n) (hz : z ∈ insert x (P x).toFinset) :
        flood P ids k z ≤ flood P ids (k+1) x := by
      rw [flood]
      simpa only [unpack_num] using
        (Finset.le_sup (f := fun u => unpack (num (flood P ids k u))) hz)
    cases hw with
    | nil => exact (ih (.nil _) (by simp)).trans (hh _ (Finset.mem_insert_self ..))
    | cons ha hw =>
      exact (ih hw (by simpa using hk)).trans
        (hh _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ((hp _ _).mpr ha))))

theorem flood_short (hp : Input G P) (hw : ∀ x, ids x < 2^w) (hw' : 0 < w)
    (i : Nat) (x : Fin n) : (num (flood P ids i x)).length ≤ w+1 := by
  obtain ⟨y,_,_,_,he⟩ := flood_origin hp ids i x
  have hh : (ids y).log2 < w := by
    by_cases hz : ids y = 0
    · simpa [hz] using hw'
    exact (Nat.log2_lt hz).mpr (hw y)
  rw [he,num,Binary.vertex_width,Nat.log2_two_pow]
  omega

def dissent (P : Neighbors n) (v : Fin n → Nat) (x : Fin n) :=
  (P x).any fun y => decide (v x ≠ unpack (num (v y)))

def approve (P : Neighbors n) (ids : Fin n → Nat) (R : Nat) (x : Fin n) : Bool :=
  !pulse P (dissent P (flood P ids R)) (2*R) x

def Unanimous (P : Neighbors n) (ids : Fin n → Nat) (R : Nat) : Prop :=
  ∀ x y, flood P ids R x = flood P ids R y

theorem near_owner (hp : Input G P) (hi : Function.Injective ids)
    (he : flood P ids R x = flood P ids R y) : ∃ p, Walk G x y p ∧ p.length ≤ 2*R := by
  obtain ⟨u,p,hp',hl,hu⟩ := flood_origin hp ids R x
  obtain ⟨v,q,hq,hk,hv⟩ := flood_origin hp ids R y
  obtain rfl := hi (hu.symm.trans (he.trans hv))
  exact ⟨_,hp'.append hq.reverse,by rw [List.length_append,rev_length];omega⟩

theorem approve_iff (hp : Input G P) (hc : Connected G) (hi : Function.Injective ids)
    (R : Nat) (x : Fin n) : approve P ids R x = true ↔ Unanimous P ids R := by
  simp only [approve,Bool.not_eq_true',← Bool.not_eq_true,pulse_iff hp,dissent,
    List.any_eq_true,decide_eq_true_eq,unpack_num]
  constructor
  · intro hn
    have hh (y : Fin n) : flood P ids R x = flood P ids R y := by
      by_contra hy
      obtain ⟨p,hp'⟩ := hc x y
      obtain ⟨z,t,_,_,_,_,ha,_,hz,ht⟩ := hp'.crossing
        (fun z => flood P ids R x = flood P ids R z) rfl hy
      obtain ⟨q,hq,hql⟩ := near_owner hp hi hz
      exact hn ⟨_,_,hq,hql,t,(hp _ _).mpr ha,fun he => ht (hz.trans he)⟩
    exact fun u v => (hh u).symm.trans (hh v)
  · rintro hall ⟨u,_,_,_,v,_,hn⟩
    exact hn (hall u v)

end RestorableShortestPaths.Distributed.Discovery
