import VeryFaulty.Tracks
namespace VeryFaulty.Unit.Tracks
open Corridor Sum
variable {S P A C : Type} {h : ℕ} (T : System S P A h) (c₀ : C)

def combine (u v : ℕ) := if u = 1 then v else u
theorem both {u v : ℕ} : combine u v = 1 ↔ u = 1 ∧ v = 1 := by unfold combine; split <;> omega

theorem combine_left {u v w : ℕ} (hu : u ≤ v) : combine u w ≤ combine v w ∨
    (1 < combine v w ∧ 1 < combine u w) := by
  unfold combine; split_ifs <;> omega

def shift (h r m : ℕ) := if r = 0 then 0 else if r = 1 then m else h
theorem shift_transition {i j u v : ℕ} (hi : i ≤ h) (hj : j ≤ h)
    (hr : u ≤ v ∨ 1 < v ∧ 1 < u)
    (he : v = 1 → u = 1 → j ≤ i) :
    shift h u j ≤ shift h v i ∧ shift h v i ≤ shift h u j + (h+1) := by
  unfold shift
  split_ifs <;> omega

def floorAt (h i : ℕ) := i*(2*(h+1)+1)
def base : Site P A C h → ℕ
  | inl (_,i,_,_) => floorAt h i.val
  | inr (inl (_,i,_,_,_)) => floorAt h i.val + (h+1)
  | inr (inr (_,i,_,_,_)) => floorAt h i.val + (h+1)+1

theorem base_step (d : Lane S P A C h) :
    base (dst T d) = base (src T c₀ d) + (h+1) := by
  rcases d with ⟨_|_,c,i,s,p,a⟩ <;>
    simp [src,dst,arrive,leave,hub,base,floorAt] ; ring

variable [DecidableEq A] [DecidableEq C]
  (c : C) (s t : S) (a b : A)

def status (i j : Fin (h+1)) (p q : P) :=
  combine (T.rank s a i p) (T.rank t b j q)

def bonus : Site P A C h → ℕ
  | inl (k,i,p,q) => shift h (status T s t a b i i p q) (if k = c then i.val else 0)
  | inr (inl (k,i,p,q,u)) => shift h (status T s t a b i.succ i.castSucc p q)
      (if k = c then if u = a then i.val else i.val+1 else 0)
  | inr (inr (k,i,p,q,v)) => shift h (status T s t a b i.succ i.castSucc p q)
      (if k = c then if v = b then i.val+1 else i.val else 0)

theorem bonus_lane (d : Lane S P A C h) :
    bonus T c s t a b (dst T d) ≤ bonus T c s t a b (src T c₀ d) ∧
    bonus T c s t a b (src T c₀ d) ≤ bonus T c s t a b (dst T d) + (h+1) := by
  rcases d with ⟨_|_,k,i,x,p,u⟩ <;>
    simp only [src,dst,hub,arrive,leave,bonus,status,Fin.val_castSucc,Fin.val_succ]
  · apply shift_transition (by split; all_goals omega) (by split_ifs <;> omega)
      (combine_left (T.down s a x u i))
    intro h₁ h₂
    have := T.unique s a x u i (both.mp h₁).1 (both.mp h₂).1
    subst u
    unfold copyAt; simp only [Fin.val_castSucc,ite_true]; split_ifs <;> simp_all
  · apply shift_transition (by split_ifs <;> omega) (by split; all_goals omega)
    · left
      unfold combine
      split
      · exact T.down t b x u i
      exact le_rfl
    intro h₁ h₂
    have := T.unique t b x u i (both.mp h₁).2 (both.mp h₂).2
    subst u; simp

theorem bonus_turn (z : RouteId S A C → Bool) (hz : z (c,s,t,a,b) = false)
    (x y : Site P A C h) (he : turn T z x y) :
    bonus T c s t a b y ≤ bonus T c s t a b x ∧
    bonus T c s t a b x ≤ bonus T c s t a b y + 2 := by
  rcases x with _|⟨k,i,p,q,u⟩|_ <;> rcases y with _|_|⟨k',i',p',q',v⟩ <;>
    simp only [turn] at he
  obtain ⟨rfl,rfl,rfl,rfl,x,y,hp,hq,hz'⟩ := he
  have bad : status T s t a b i.succ i.castSucc p q = 1 → k = c → u = a → v = b → False := by
    intro h r e f
    subst k u v
    obtain ⟨hp',hq'⟩ := both.mp h
    obtain rfl := T.inj a i.succ (hp.symm.trans ((T.exact_pos _ _ _ _).mp hp'))
    obtain rfl := T.inj b i.castSucc (hq.symm.trans ((T.exact_pos _ _ _ _).mp hq'))
    simp_all
  simp only [bonus,shift]
  split_ifs <;> first | omega | solve_by_elim

omit [DecidableEq A] [DecidableEq C] in
theorem base_turn (z : RouteId S A C → Bool)
    (x y : Site P A C h) (he : turn T z x y) : base y = base x + 1 := by
  rcases x with _|⟨k,i,p,q,u⟩|_ <;> rcases y with _|_|⟨k',i',p',q',v⟩ <;>
    simp only [turn] at he
  obtain ⟨_,rfl,_⟩ := he; rfl

variable [Fintype S] [Fintype P] [Fintype A] [Fintype C]

omit [DecidableEq A] [DecidableEq C] in
theorem separated (z : RouteId S A C → Bool) : Separated (G T c₀ z) (X T c₀) Y (length h) := by
  have hf : Feasible (G T c₀ z) one (interpolate (links T c₀ z) base) := by
    apply extend
    · intro x y he
      rw [base_turn T z x y he]; omega
    intro d _
    simp only [links,base_step T c₀ d]; omega
  intro i j d p
  simpa [interpolate,X,Y,hub,base,length,floorAt] using potential hf p

theorem far (z : RouteId S A C → Bool) (hz : z (c,s,t,a,b) = false) :
    Far (G T c₀ z) (X T c₀ (s,t)) (Y (y T (c,s,t,a,b))) (length h+h) := by
  let φ := fun r => base r + bonus T c s t a b r
  have hf : Feasible (G T c₀ z) one (interpolate (links T c₀ z) φ) := by
    apply extend
    · intro x y he
      have := bonus_turn T c s t a b z hz x y he
      simp only [φ,base_turn T z x y he]
      omega
    intro d _
    have := bonus_lane T c₀ c s t a b d
    simp only [φ,links,base_step T c₀ d]
    omega
  have r (i : Fin (h+1)) :
      status T s t a b i i (T.pos s a i) (T.pos t b i) = 1 :=
    both.mpr ⟨(T.exact_pos _ _ _ _).mpr rfl,(T.exact_pos _ _ _ _).mpr rfl⟩
  have r₀ := r 0
  rw [T.initial,T.initial] at r₀
  intro d p
  simpa [interpolate,X,Y,hub,base,length,floorAt,φ,bonus,y,r₀,r,shift] using potential hf p

theorem code (hh : 0 < h) : Code (G T c₀) (X T c₀) Y x (y T) (length h) h := by
  refine ⟨clean T c₀,separated T c₀,?_,?_⟩
  · rintro z ⟨k,u,v,r,l⟩ hz
    exact route T c₀ hh z k u v r l hz
  · rintro z ⟨k,u,v,r,l⟩ hz
    exact far T c₀ k u v r l z hz

end VeryFaulty.Unit.Tracks
