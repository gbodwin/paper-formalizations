import SubsetFT.Trim
namespace SubsetFT.Directed
variable {n K : Nat} {s x v t : Fin n} {p : Fin n → Fin n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {G R : Rel n}
open Std Scale
def fault (p : Fin n → Fin n) (dV : Bool) (x : Fin n) : Fault n :=
  if dV then .vertex x else .edge (p x) x

theorem atHead (p : Fin n → Fin n) (dV : Bool) (x : Fin n) : Marker (fault p dV x) x := by
  cases dV
  · exact (edgeMarks _ _).2
  · exact vertexMark _

/-- A minimum path never returns to its start after an arc. -/
theorem noReturn (pos : Positive G w) (sub : Sub R G) {a : A}
    (q : Walk R w x t a) (best : Best G w x t a) (u : Fin n) :
    Walk (cut R (.edge u x)) w x t a := by
  induction q with
  | nil => exact .nil
  | @step i j b z e ih =>
    have k : Best G w x i b :=
      ⟨z.mono sub,fun _ r => (shift _ _ _).mp (best.2 (.step r (sub e)))⟩
    refine .step (ih k) ⟨e,?_⟩
    rintro ⟨_,rfl⟩
    have small := best.2 .nil
    rw [comm] at small
    exact pos (sub e) (le_trans (grow (k.1.ge pos)) small)

variable {dV : Bool}
theorem belongs (pos : Positive G w) (out : Out G (tree G p) w s)
    (h : Relevant G (tree G p) w s t (fault p dV x)) : Below G w s p x t := by
  obtain ⟨_,_,l,_,best,_,r⟩ := obstruct pos out.1 (fun j => out.2 j) h.2 h.1 (atHead p dV x)
  exact ⟨_,_,l,r,best⟩

/-- A hard vertex is a descendant of the fault but not a tree ancestor
of the terminal. This includes the case of a directed cycle through the fault. -/
theorem location (pos : Positive G w) (out : Out G (tree G p) w s)
    (back : InTree G R w t) (h : Hard G (tree G p) R w s t (fault p dV x) v) :
    Below G w s p x v ∧ ¬Below G w s p v t := by
  obtain ⟨r,l,q,a,b⟩ := h
  obtain ⟨i,j,sx,_,sv,_,path⟩ := obstruct pos out.1 (fun z => out.2 z) a l (atHead p dV x)
  obtain ⟨d,e,vx,xt,vt,_⟩ := obstruct pos back.1 (fun z => back.2 z) b q (atHead p dV x)
  obtain ⟨_,_,sx',xt',st,_⟩ := obstruct pos out.1 (fun z => out.2 z) r.2 r.1 (atHead p dV x)
  rw [sx'.unique sx,xt'.unique xt] at st
  refine ⟨⟨_,_,sx,path,sv⟩,?_⟩
  rintro ⟨u,z,sv',w',st'⟩
  rw [sv'.unique sv,assoc] at st'
  have eq := cancel (by rw [comm (j+z) i,comm e i]; exact st'.unique st : (j+z)+i = e+i)
  have small : d+e ≤ e := by
    have h' := vt.2 (w'.mono out.1)
    rw [← eq] at h' ⊢
    exact le_trans h' (by rw [comm];exact grow ((path.mono out.1).ge pos))
  have same := walkZero pos vx.1 ((shift _ _ e).mp
    (show d+e ≤ 0+e by rwa [zero_add]))
  subst v
  cases dV with
  | false => exact b ⟨_,xt,noReturn pos back.1 (back.2 xt) xt (p x)⟩
  | true =>
    obtain ⟨_,m⟩ := l
    cases m with
    | nil => exact a ⟨0,⟨.nil,fun _ z => z.ge pos⟩,.nil⟩
    | step _ h' => exact h'.2.2 rfl

variable {S : Hit.V n} {B : Rel n}
open Classical in
noncomputable def targets (B : Rel n) (S : Hit.V n) (x : Fin n) :=
  S.filter fun t => decide (B x t)
theorem targetMem : t ∈ targets B S x ↔ t ∈ S ∧ B x t := by simp [targets]
noncomputable def band (B : Rel n) (S : Hit.V n) (K : Nat) (x : Fin n) :=
  (targets B S x).length / K

theorem bandSmall (B : Rel n) (S : Hit.V n) (pk : 0 < K) (lim : S.length < K*K)
    (x : Fin n) : band B S K x < K :=
  (Nat.div_lt_iff_lt_mul pk).mpr (Nat.lt_of_le_of_lt (List.length_filter_le _ _) lim)

/-- At a fixed ancestor, all descendants in the same positive count band
share all but fewer than K of its targets. Band zero pays for all its targets. -/
theorem exceptions (B : Rel n) (S : Hit.V n) (nd : S.Nodup)
    (trans : ∀ {x y z}, B x y → B y z → B x z)
    (lam : ∀ {x y z}, B x z → B y z → B x y ∨ B y x)
    (pk : 0 < K) (x : Fin n) :
    ∃ X : Hit.V n, X.length ≤ K ∧ ∀ t, t ∈ S → B x t → t ∉ X →
      ∀ v, B x v → band B S K v = band B S K x → B v t := by
  classical
  let A := targets B S
  let j := band B S K x
  have ndA : ∀ y, (A y).Nodup := fun _ => nd.sublist List.filter_sublist
  have small : (A x).length < j*K+K := by
    have h := Nat.div_add_mod (A x).length K
    have m := Nat.mod_lt (A x).length pk
    change (A x).length < (A x).length / K * K + K
    rw [Nat.mul_comm]; omega
  by_cases z : j = 0
  · rw [z,Nat.zero_mul] at small
    exact ⟨A x,by omega,fun _ ht b no => False.elim (no (targetMem.mpr ⟨ht,b⟩))⟩
  let W := fun v => B x v ∧ band B S K v = j
  by_cases any : ∃ v, W v
  · obtain ⟨v,hv⟩ := any
    obtain ⟨y,_,_,⟨hy,rfl⟩,least⟩ := minimum (A := Nat) (List.finRange n)
      (fun i l => W i ∧ l = (A i).length)
      (fun _ _ c h => ⟨c,h,fun _ k => Nat.le_of_eq (h.2.trans k.2.symm)⟩)
      ⟨v,List.mem_finRange _,_,hv,rfl⟩
    have low : ∀ i, W i → j*K ≤ (A i).length := by
      intro i h
      rw [← h.2,Nat.mul_comm]
      exact Nat.mul_div_le _ _
    have contain : ∀ {a b}, B a b → A b ⊆ A a := by
      intro a b ab u hu
      obtain ⟨m,k⟩ := targetMem.mp hu
      exact targetMem.mpr ⟨m,trans ab k⟩
    let X := (A x).filter fun u => !(A y).contains u
    have avoidY : ∀ u, u ∈ X → u ∉ A y := by simp [X]
    have joint : (X ++ A y).Nodup := List.pairwise_append.mpr
      ⟨(ndA x).sublist List.filter_sublist,ndA y,
        fun u hu b hb eq => avoidY _ hu (eq.symm ▸ hb)⟩
    have le := joint.length_le_of_subset (l₂ := A x) (fun _ h =>
      (List.mem_append.mp h).elim (fun k => (List.mem_filter.mp k).1) (fun m => contain hy.1 m))
    rw [List.length_append] at le
    have ly := low y hy
    refine ⟨X,by omega,?_⟩
    intro t ht hxt no u xu eq
    have yt : t ∈ A y := by
      apply Classical.byContradiction
      intro h
      exact no (List.mem_filter.mpr ⟨targetMem.mpr ⟨ht,hxt⟩,by simp [h]⟩)
    have wu : W u := ⟨xu,eq⟩
    have meet : ∃ b, b ∈ A y ∧ b ∈ A u := by
      apply Classical.byContradiction
      intro h
      have both : (A y ++ A u).Nodup := List.pairwise_append.mpr
        ⟨ndA y,ndA u,fun a ha b hb e => h ⟨b,e ▸ ha,hb⟩⟩
      have l := both.length_le_of_subset (l₂ := A x) (fun _ h =>
        (List.mem_append.mp h).elim (fun m => contain hy.1 m) (fun m => contain xu m))
      rw [List.length_append] at l
      have lu := low u wu
      have jk : K ≤ j*K := by simpa using Nat.mul_le_mul_right K (show 1 ≤ j by omega)
      omega
    obtain ⟨b,by',bu⟩ := meet
    rcases lam (targetMem.mp by').2 (targetMem.mp bu).2 with yu|uy
    · apply Classical.byContradiction
      intro bad
      have nmem : t ∉ A u := fun h => bad (targetMem.mp h).2
      have l := (List.nodup_cons.mpr ⟨nmem,ndA u⟩).length_le_of_subset (l₂ := A y)
        (fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ yt) (fun m => contain yu m))
      rw [List.length_cons] at l
      have := least u (List.mem_finRange _) _ ⟨wu,rfl⟩
      omega
    · exact trans uy (targetMem.mp yt).2
  exact ⟨[],Nat.zero_le _,fun _ _ _ _ u xu eq => False.elim (any ⟨u,xu,eq⟩)⟩
end SubsetFT.Directed
