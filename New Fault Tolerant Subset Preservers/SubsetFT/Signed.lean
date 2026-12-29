import SubsetFT.Repair33
namespace SubsetFT.Unlabelled
open Std Scale
variable {n : Nat} {s t u v : Fin n} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A} {a c : A}

theorem offset [Neg A] (inv : ∀ x : A, x + -x = 0) (xs : List A) :
    ∃ c : A, 0 ≤ c ∧ ∀ x, x ∈ xs → 0 ≤ x+c := by
  induction xs with
  | nil => exact ⟨0,le_refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨c,h,k⟩ := ih
    rcases le_total (a:=-x) (b:=c) with p|p
    · refine ⟨c,h,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|g
      · exact (inv y) ▸ (leftShift (c:=y)).mpr p
      exact k _ g
    refine ⟨-x,le_trans h p,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|g
    · rw [inv];exact le_refl _
    exact le_trans (k y g) (leftShift.mpr p)

def times (c : A) : Nat → A
| 0 => 0
| i+1 => times c i+c

theorem plus (c : A) (i j : Nat) : times c (i+j) = times c i+times c j := by
  induction j with
  | zero => simp [times,add_zero]
  | succ j ih => rw [Nat.add_succ,times,ih,times,assoc]

theorem floor (h : 0 ≤ c) (j : Nat) : 0 ≤ times c j := by
  induction j with
  | zero => exact le_refl _
  | succ j ih => exact le_trans ih (grow h)

noncomputable def tax (G : Rel n) (c : A) (s t : Fin n) := times c (rank G t - rank G s)
noncomputable def adjust (G : Rel n) (c : A) (w : Cost n A) : Cost n A :=
  fun u v => w u v + tax G c u v

theorem reweight [Neg A] (inv : ∀ x : A, x + -x = 0) (dag : DAG G) (w : Cost n A) :
    ∃ c, Nonnegative G (adjust G c w) := by
  obtain ⟨c,h,k⟩ := offset inv ((cross (List.finRange n) (List.finRange n)).map
    fun e => w e.1 e.2)
  refine ⟨c,?_⟩
  intro u v e
  have hi := strict dag e
  apply le_trans (k (w u v) (List.mem_map.mpr ⟨(u,v),cross_mem.mpr
    ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩))
  apply leftShift.mpr
  unfold tax
  rw [show rank G v-rank G u = (rank G v-rank G u-1)+1 by omega,times,comm]
  exact grow (floor h _)

omit [LE A] [Scale A] in
theorem ranked (dag : DAG G) (sub : Sub H G) (q : Walk H w s u a) : rank G s ≤ rank G u := by
  induction q with
  | nil => exact Nat.le_refl _
  | step _ e ih => exact Nat.le_trans ih (Nat.le_of_lt (strict dag (sub e)))

theorem telescope (su : rank G s ≤ rank G u) (uv : rank G u < rank G v) :
    a + tax G c s u + adjust G c w u v = a+w u v+tax G c s v := by
  unfold adjust tax
  rw [show rank G v-rank G s = rank G u-rank G s+(rank G v-rank G u) by omega,plus,
    ← assoc,assoc a,comm (times _ _) (w _ _),← assoc,assoc (a+w u v)]

theorem charge (dag : DAG G) (sub : Sub H G) (c : A) (q : Walk H w s t a) :
    Walk H (adjust G c w) s t (a+tax G c s t) := by
  induction q with
  | nil => simp [tax,times,add_zero];exact .nil
  | step q e ih => rw [← telescope (ranked dag sub q) (strict dag (sub e))];exact .step ih e

theorem refund (dag : DAG G) (sub : Sub H G) (q : Walk H (adjust G c w) s t a) :
    ∃ d, Walk H w s t d ∧ a = d+tax G c s t := by
  induction q with
  | nil => exact ⟨0,.nil,by simp [tax,times,add_zero]⟩
  | step _ e ih =>
    obtain ⟨d,r,rfl⟩ := ih
    exact ⟨_,.step r e,telescope (ranked dag sub r) (strict dag (sub e))⟩

theorem removeTax {P : Rel n} {F : Fault n → Prop} (dag : DAG G)
    (pr : Preserves G H (adjust G c w) P F) : Preserves G H w P F := by
  refine preserves_of_route pr.1 ?_
  rintro f hf x y g b ⟨d,r,l⟩
  obtain ⟨_,q,h⟩ := (pr.2 f hf _ _ g _).mp
    ⟨_,charge dag (cutSub _ _) c r,le_refl _⟩
  obtain ⟨a,k,rfl⟩ := refund dag (fun _ _ e => pr.1 e.1) q
  exact ⟨_,k,le_trans ((shift _ _ _).mp h) l⟩

variable [Neg A]
theorem signed32 (inv : ∀ x : A, x + -x = 0) (dag : DAG G) (w : Cost n A) (s t : Fin n) :
    ∃ H, AtMost true H (3*n) ∧ Preserves G H w (onePair s t) (single true true) := by
  obtain ⟨_,nn⟩ := reweight inv dag w
  obtain ⟨H,le,k⟩ := theorem32 nn dag s t
  exact ⟨H,le,removeTax dag k⟩

theorem signedJoint (inv : ∀ x : A, x + -x = 0) (dag : DAG G) (w : Cost n A) (s t : Fin n) :
    ∃ H, AtMost true H (4*n) ∧ Preserves G H w (onePair s t) (General true) := by
  obtain ⟨_,nn⟩ := reweight inv dag w
  obtain ⟨H,le,k⟩ := joint nn dag s t
  exact ⟨H,le,removeTax dag k⟩

theorem signed33 (inv : ∀ x : A, x + -x = 0) (dag : DAG G) (w : Cost n A)
    (S : Hit.V n) (nd : S.Nodup) :
    ∃ H, AtMost true H (68*n*S.length*depth n) ∧ Preserves G H w (productPairs S S) (General true) := by
  obtain ⟨_,nn⟩ := reweight inv dag w
  obtain ⟨H,le,k⟩ := theorem33 nn dag S nd
  exact ⟨H,le,removeTax dag k⟩
end SubsetFT.Unlabelled
