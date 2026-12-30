import Inside58
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {E : V → V → Prop} {q : Query F J} {i j m n : ℕ}
  [Inhabited V] (S : Setup F J P t h d E q)

def Position (F J : Alphabet l) (P : Unequal.Ports F J V) (t d : ℕ) (E : V → V → Prop)
    (q : Query F J) (j i : ℕ) (z : Expanded F J t V) : Prop :=
  (j≤ i*(t+d) ∧ ∃ u, z=put F J t i (site F J q i) u ∧
    (0 < i ∧ i<2*l → Trace E (P.left q.a) (P.right q.b) d
      (if i%2=0 then i*(t+d)-j else j-arrival t d i) u)) ∨
  (i*(t+d)<j ∧ ∃ hi : i<2*l, z=wire F J P t (mainLine F J q i hi) (j-i*(t+d)))

include S in
theorem pinTime {z} (w : Here F J P t d E q j z) :
    ∃ i : ℕ, i*(t+d)≤j+d ∧ j+d<(i+1)*(t+d) ∧ Position F J P t d E q j i z := by
  have ht := S.ht
  have hl := S.hl
  obtain ⟨R,f,_⟩ := far S.sym S.long
  have k := allTimes F J P S f w
  rcases z with ⟨b,x⟩|⟨r,x,u⟩|⟨e,r⟩
  · cases b
    · have g : Here F J P t d E q j (put F J t 0 x default) := by simpa [put] using w
      have a := canonicalPut F J P S (Nat.zero_le _) ⟨_,g⟩
      simp [stamp,raw,layer] at k
      refine ⟨0,by simp,by simp;omega,.inl ⟨by omega,default,?_,by omega⟩⟩
      simp [put,← a]
    have g : Here F J P t d E q j (put F J t (2*l) x default) := by
      simpa [put,show 2*l≠0 by omega] using w
    have a := canonicalPut F J P S le_rfl ⟨_,g⟩
    have g' : arrival t d (2*l)=j := by simpa [stamp,raw,layer,arrival] using k
    have m := depart (t:=t) (d:=d) (show 0<2*l by omega)
    refine ⟨2*l,by omega,by rw [Nat.succ_mul];omega,.inl ⟨by omega,default,?_,by omega⟩⟩
    simp [put,← a,show 2*l≠0 by omega]
  · have a : .inr (.inl (r,x,u)) = put F J t (r.val+1) x u := by
      simp [put,show r.val+1<2*l by omega]
    rw [a] at w ⊢
    obtain ⟨b,m,n,k'⟩ := cellTrace F J P S (by omega) (by omega) w
    have z := depart (t:=t) (d:=d) (show 0<r.val+1 by omega)
    refine ⟨r.val+1,by omega,by rw [Nat.succ_mul];omega,.inl ⟨n,u,by rw [b],fun _ => k'⟩⟩
  have g : .inr (.inr (e,r)) = wire F J P t e (r.val+1) := by
    simp [wire,show r.val+1<t by omega]
  have c : aboard F J P t d E q (wire F J P t e (r.val+1)) := g ▸ (show aboard F J P t d E q (.inr (.inr (e,r))) from ⟨_,w⟩)
  obtain ⟨a,b⟩ := both F J P S (by omega) c (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨hi,y,_⟩ := standard F J P S a b
  change rowNo F J e*(t+d)+(r.val+1)=j at k
  refine ⟨rowNo F J e,by omega,by rw [Nat.succ_mul];omega,.inr ⟨by omega,hi,?_⟩⟩
  rw [show j-rowNo F J e*(t+d)=r.val+1 by omega,← y]
  exact g

include S in
theorem rigidStep (h : Rigid E (P.left q.a) (P.right q.b) d) :
    Rigid (track F J P t E) (start F J t q.x) (last F J t (request F J q).2) (cost l t d) := by
  intro j x y w z
  obtain ⟨i,a,b,c⟩ := pinTime F J P S w
  obtain ⟨r,e,f,g⟩ := pinTime F J P S z
  have u : i=r := by
    rcases lt_trichotomy i r with l|l|l
    · exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul_right (t+d) l).trans e)) b)
    · exact l
    exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul_right (t+d) l).trans a)) f)
  subst r
  rcases c with ⟨m,u,rfl,p⟩|⟨m,hi,rfl⟩ <;> rcases g with ⟨n,v,rfl,s⟩|⟨n,hj,rfl⟩
  · by_cases k : 0 < i ∧ i<2*l
    · rw [h _ _ _ (p k) (s k)]
    simp [put,k]
  · omega
  · omega
  rfl

end Tower
end
