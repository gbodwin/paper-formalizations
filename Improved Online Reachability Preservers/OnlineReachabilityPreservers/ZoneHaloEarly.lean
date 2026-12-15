import OnlineReachabilityPreservers.ZoneHaloArc

/-! A two-step entrance bounds the last possible early landing. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

theorem Core.earlyBound (h : Core rows kept) (start : x ∈ kept P) (on : y ∈ rows P)
    (first : Before kept D y t) (second : Before kept E t x)
    (de : D ≠ E) (pd : P ≠ D) (pe : P ≠ E) :
    score rows (Early rows) P x ≤ (rows P).idxOf y := by
  refine h.early.bound (fun _ _ _ _ e => e.1) start on ?_
  rintro z b ⟨zx,A,B,C,u,v,rfl,diff,nd,f,m,l,lt⟩ off yz
  have hd := apart off first.1
  have he := apart off second.1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at diff
  have tz : t ≠ z := fun e => h.notOn pd.symm (h.lift first) on (e.symm ▸ zx.1)
  have uz : u ≠ z := fun e => h.notOn (Ne.symm diff.1) f zx.2.1 (e.symm ▸ zx.1)
  refine h.ban yz (.cons ⟨h.lift first,fun e => (tz e).elim⟩
    (.cons ⟨h.lift second,fun e => (listBefore_ne zx e.symm).elim⟩
    (.cons ⟨f,fun e => (uz e).elim⟩ (.cons ⟨m,fun e => (listBefore_ne l e).elim⟩
    (.cons ⟨l,fun _ => lt⟩ (.nil _)))))) ?_ ?_ (by simp)
  · exact List.nodup_cons.mpr ⟨fun e => (List.mem_cons.mp e).elim de hd,
      List.nodup_cons.mpr ⟨he,nd⟩⟩
  simp [pd,pe,diff.1,diff.2.1,diff.2.2]

/-- The competing chain cannot return along two active rows and finish early. -/
theorem Base.two (h : Base rows) (on : x ∈ rows P) (last : z ∈ rows P)
    (xz : x ≠ z) (a : Before rows A x y) (b : Before rows B y z)
    (pa : P ≠ A) (pb : P ≠ B) (ab : A ≠ B) : ¬ B < P := by
  intro early
  rcases listBefore_total (paths := rows) on last xz with d|d
  · exact h.ban d (.cons ⟨a,fun e => (listBefore_ne b e).elim⟩
      (.cons ⟨b,fun _ => early⟩ (.nil _))) (by simp [ab]) (by simp [pa,pb]) (by simp)
  exact h.triangle d a b pa pb ab

theorem Base.three (h : Base rows) (on : x ∈ rows P) (last : w ∈ rows P)
    (xw : x ≠ w) (a : Before rows A x y) (b : Before rows B y z) (c : Before rows C z w)
    (pa : P ≠ A) (pb : P ≠ B) (pc : P ≠ C) (ab : A ≠ B) (ac : A ≠ C)
    (bc : B ≠ C) (early : C < P) : Early rows P x w [A,B,C] := by
  rcases listBefore_total (paths := rows) on last xw with d|d
  · have yw : y ≠ w := fun e => h.notOn pa.symm a on (e.symm ▸ last)
    exact (h.ban d (.cons ⟨a,fun e => (yw e).elim⟩
      (.cons ⟨b,fun e => (listBefore_ne c e).elim⟩
      (.cons ⟨c,fun _ => early⟩ (.nil _)))) (by simp [ab,ac,bc])
      (by simp [pa,pb,pc]) (by simp)).elim
  exact ⟨d,A,B,C,y,z,rfl,by simp [pa,pb,pc],by simp [ab,ac,bc],a,b,c,early⟩

end OnlineReachabilityPreservers.SevenRanks
