import Path58
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {E : V → V → Prop} {q : Query F J} {i j m n : ℕ}
  [Inhabited V] (S : Setup F J P t h d E q)

def timeAt (t d i k : ℕ) := arrival t d i + if i%2=0 then d-k else k

variable (rig : Rigid E (P.left q.a) (P.right q.b) d)
include S rig in
theorem liftTime (g : 0 < i) (a : i<2*l) {u : V} (w : Trace E (P.left q.a) (P.right q.b) d j u) :
    Here F J P t d E q (timeAt t d i j) (put F J t i (site F J q i) u) := by
  have p := travel F J P (fun _ _ => E) q S.hl S.ht (fun _ _ => S.sym) (fun _ => S.safe)
  have dep := depart (d:=d) (t:=t) g
  have low : arrival t d i ≤ timeAt t d i j := Nat.le_add_right _ _
  have high : timeAt t d i j ≤ i*(t+d) := by
    have := w.1;unfold timeAt;split <;> omega
  have cut : i*(t+d) ≤ cost l t d := by
    rw [mul_add,cost]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ a.le) (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨z,zp⟩ := divideTrace p (high.trans cut)
  obtain ⟨r,lo,hi,m⟩ := pinTime F J P S zp
  have ht := S.ht
  have eq : r=i := by
    rcases lt_trichotomy r i with e|e|e
    · have := Nat.mul_le_mul_right (t+d) (show r+1 ≤ i from e)
      omega
    · exact e
    have k := Nat.mul_le_mul_right (t+d) (show i+1≤r from e)
    rw [Nat.succ_mul] at k;omega
  subst r
  obtain ⟨_,v,rfl,f⟩ := m.resolve_right (fun s => high.not_gt s.1)
  have f' := f ⟨g,a⟩
  have eq : (if i%2=0 then i*(t+d)-timeAt t d i j else timeAt t d i j-arrival t d i)=j := by
    have := w.1
    unfold timeAt;split_ifs <;> omega
  rw [eq] at f'
  rw [rig _ _ _ w f']
  exact zp

include S rig in
theorem liftFollows (g : 0 < i) (a : i<2*l) {u v : V}
    (w : Follows E (P.left q.a) (P.right q.b) d u v) :
    Uses (track F J P t E) (start F J t q.x) (last F J t (request F J q).2) (cost l t d)
      (put F J t i (site F J q i) u) (put F J t i (site F J q i) v) := by
  obtain ⟨j,c,b⟩ := w
  have r := liftTime F J P S rig g a c
  have s := liftTime F J P S rig g a b
  by_cases h : i%2=0
  · have e : timeAt t d i j=timeAt t d i (j+1)+1 := by
      have := b.1
      simp only [timeAt,ite_eq_left h];omega
    rw [e] at r
    exact Or.inr ⟨_,s,r⟩
  have e : timeAt t d i (j+1)=timeAt t d i j+1 := by
    simp [timeAt,h,add_assoc]
  rw [e] at s
  exact Or.inl ⟨_,r,s⟩

end Tower
end
