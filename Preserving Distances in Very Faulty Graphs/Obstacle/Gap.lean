import Obstacle.Product
namespace VeryFaulty.Unit.AB
open Tracks Corridor Sum Finset
variable {S P A C : Type} {h : ℕ} (T : System S P A h) (o : C)
def level : Joint P C h → ℕ
  | inl (_,i,_,_) => 2*i.val
  | inr (_,i,_,_) => 2*i.val+1

def plain (x : Port P A C h) := level x.1*(6*h+2)+if x.2.1 then 1 else 0

theorem edge (d : Lane S P A C h) :
    plain (inP T d) = plain (outP T o d) + (6*h+1) := by
  rcases d with ⟨_|_,c,i,s,p,a⟩ <;> simp [plain,level,inP,outP,oddJ,evenJ] <;> ring

variable [DecidableEq C] [DecidableEq A] (c : C) (s t : S) (a b : A)
def extra : Port P A C h → ℕ
  | (inl (k,i,p,q),_,_) => bonus T c s t a b (hub k i p q)
  | (inr (k,i,p,q),f,u) =>
    shift h (status T s t a b i.succ i.castSucc p q)
      (if k = c then if f then if u = some (k,b) then i.val+1 else i.val
        else if u = some (k,a) then i.val else i.val+1 else 0)

theorem lane (d : Lane S P A C h) :
    extra T c s t a b (inP T d) ≤ extra T c s t a b (outP T o d) ∧
    extra T c s t a b (outP T o d) ≤ extra T c s t a b (inP T d)+(h+1) := by
  have p := bonus_lane T o c s t a b d
  rcases d with ⟨_|_,k,i,x,y,u⟩ <;>
    simpa [outP,inP,extra,evenJ,oddJ,bonus,src,dst,hub,arrive,leave] using p

theorem local_bound [Fintype P] [Fintype A] [Fintype C] {z : RouteId S A C → Bool} (hz : z (c,s,t,a,b) = false)
    (x y : Port P A C h) (eq : x.1 = y.1) (ord : before x y)
    (keep : ∀ r, Own T r x y → z r = true) :
    plain y + extra T c s t a b y ≤ plain x + extra T c s t a b x + 1 ∧
    plain x + extra T c s t a b x ≤ plain y + extra T c s t a b y + 1 := by
  rcases x with ⟨j,f,u⟩
  rcases y with ⟨l,g,v⟩
  change j = l at eq
  subst l
  rcases j with ⟨k,i,p,q⟩|⟨k,i,p,q⟩
  · simp only [plain,extra]; split_ifs <;> omega
  have bad : status T s t a b i.succ i.castSucc p q = 1 → k = c → f = false →
      g = true → u = some (k,a) → v = some (k,b) → False := by
    rintro h rfl rfl rfl rfl rfl
    obtain ⟨e,w⟩ := both.mp h
    have := keep (k,s,t,a,b) (by simp [Own,(T.exact_pos _ _ _ _).mp e,(T.exact_pos _ _ _ _).mp w])
    rw [hz] at this; contradiction
  have ord' : f = true → g = true := by
    rcases ord with ⟨r,_⟩|⟨r,_⟩
    · change f = false at r; simp [r]
    · exact fun e => r.symm.trans e
  simp only [plain,extra,shift]
  cases f <;> cases g <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> first | omega | solve_by_elim | grind

variable [Fintype S] [Fintype A] [Fintype P] [Fintype C]

omit [DecidableEq C] [DecidableEq A] in
theorem sep (z : RouteId S A C → Bool) :
    Separated (core T o z) (left T o) right (dist h) := by
  have hf : Feasible (core T o z) one (interpolate (network T o z) plain) := by
    apply Corridor.extend
    · intro x y he
      unfold plain; rw [he.1]; split_ifs <;> omega
    intro d _
    simp only [network,edge T o d]; omega
  intro i j d p
  have e := potential hf p
  simp [interpolate,plain,level] at e
  unfold dist
  convert e using 1
  ring

theorem missing (z : RouteId S A C → Bool) (hz : z (c,s,t,a,b) = false) :
    Far (core T o z) (left T o (s,t)) (right (y T (c,s,t,a,b))) (dist h+h) := by
  let φ := fun x => plain x + extra T c s t a b x
  have hf : Feasible (core T o z) one (interpolate (network T o z) φ) := by
    apply Corridor.extend
    · exact fun x y m => local_bound T c s t a b hz x y m.1 m.2.1 m.2.2
    intro d _
    have := lane T o c s t a b d
    simp only [φ,network,edge T o d]; omega
  have r (i : Fin (h+1)) :
      status T s t a b i i (T.pos s a i) (T.pos t b i) = 1 :=
    both.mpr ⟨(T.exact_pos _ _ _ _).mpr rfl,(T.exact_pos _ _ _ _).mpr rfl⟩
  have r₀ := r 0
  rw [T.initial,T.initial] at r₀
  intro d p
  have e := potential hf p
  simp [interpolate,plain,level,φ,extra,bonus,y,r₀,r,shift] at e
  unfold dist
  convert e using 1
  ring

theorem code (hh : 0 < h) :
    Code (core T o) (left T o) right x (y T) (dist h) h := by
  refine ⟨simple T o,sep T o,?_,?_⟩
  · rintro z ⟨k,u,v,r,l⟩ hz
    exact survives T o hh z k u v r l hz
  · rintro z ⟨k,u,v,r,l⟩ hz
    exact missing T o k u v r l z hz
end VeryFaulty.Unit.AB
