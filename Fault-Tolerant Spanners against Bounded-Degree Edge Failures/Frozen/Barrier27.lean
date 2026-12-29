prelude
import Split27
namespace Coordinate
open JointCover Fabric Moving
variable {A V : Type} [DecidableEq V] {g : A → V × V} {D : List A} {G : List (V × V)}
  {W q B H h s C i : Nat}

def Adj (G : List (V × V)) (x y : V) := (x,y) ∈ G ∨ (y,x) ∈ G
def Expands (G : List (V × V)) (W h s B : Nat) :=
  Expansion (Adj G) (WeightedUnit (fun _ => W)) h s 1 B

omit [DecidableEq V] in
theorem localDemand (t : ∀ a ∈ D, AtMost id G h (g a)) :
    Local (Adj G) h (D.map g) := by
  intro e m
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
  obtain ⟨p,y,l,k⟩ := t a ha
  exact ⟨p,y,fun x hx => .inr (.inl (k x hx)),by simpa [mconst] using l⟩

theorem blocked (ex : Expands G W h s B) (hw : 0<W) (hp : 0<s*h)
    (t : ∀ a ∈ D, AtMost id G h (g a)) (l : Directed g D (q*W))
    {w : V × V → Nat} (wc : Cut (Adj G) (s*h) w)
    (z : ∀ a ∈ D, ¬Near (Adj G) w (s*h) (g a)) :
    D.length*(s*h) ≤ q*(mass G w*B) := by
  have lim : ∀ X : List A, X ⊆ D → Directed g X W → X.length ≤ mass G w*B/(s*h) := by
    intro X sub cap
    have hu : WeightedUnit (fun _ => W) (X.map g) := by
      intro r v
      rw [mapMass]
      exact cap r v
    have m := ex _ hu (localDemand (fun a ha => t a (sub ha))) G (by
      intro x y r;exact r) _ wc
    rw [mapMass,Nat.mul_one] at m
    apply (Nat.le_div_iff_mul_le hp).mpr
    apply Nat.le_trans _ m
    apply Nat.mul_le_mul_right
    have e : X.length=mass X (fun _ => 1) := by simp [mconst]
    rw [e]
    apply mono
    intro a ha
    simp [sep,z a (sub ha)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (spread hw l lim))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

noncomputable def barrier (G U : List (V × V)) (T H : Nat) (e : V × V) : Nat := by
  classical
  exact if e.1≠e.2 ∧ ∀ z ∈ G, (z=e ∨ z=e.swap) → T ≤ mass U (hit z) then H else 0

variable {U : List (V × V)} {T : Nat}
theorem barrierCut : Cut (Adj G) H (barrier G U T H) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    simp only [barrier,Prod.swap,ne_comm,or_comm]
  · intro x;simp [barrier]
  · intro x y _;unfold barrier;split <;> omega

theorem price (nd : G.Nodup) :
    mass G (barrier G U T H)*T ≤ U.length*H := by
  have b : mass G (fun e => mass U (hit e)) ≤ U.length := by
    unfold hit
    rw [swapMass]
    have eq : U.length=mass U (fun _ => 1) := by simp [mconst]
    rw [eq]
    apply mono
    intro x _
    have r := oneHit nd x
    unfold hit at r
    simpa only [eq_comm] using r
  apply Nat.le_trans _ (Nat.mul_le_mul_right H b)
  rw [←mscale,←mscale]
  apply mono
  intro e he
  unfold barrier
  split
  next k => rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ (k.2 e he (.inl rfl))
  next => simp

def usable (G U : List (V × V)) (T : Nat) :=
  G.filter (fun e => decide (mass U (hit e) < T))

theorem openPath {x y : V} {p : List (V × V)}
    (t : Trail id x y p) (v : ∀ e ∈ p, ValidArc (Adj G) e)
    (l : p.length+mass p (barrier G U T H) ≤ H) :
    AtMost id (usable G U T) p.length (x,y) := by
  induction t with
  | stay x => exact ⟨[],.stay x,Nat.le_refl _,by simp⟩
  | step e =>
    rcases e with ⟨a,b⟩
    by_cases eq : a=b
    · subst b;exact ⟨[],.stay _,by simp,by simp⟩
    have u : ¬(∀ z ∈ G, z=(a,b) ∨ z=(b,a) → T ≤ mass U (hit z)) := by
      intro bad
      rw [mcons,mnil,List.length_singleton,show barrier G U T H (a,b) = H by
        simp only [barrier,Prod.swap];exact ite_eq_left ⟨eq,bad⟩] at l
      omega
    apply Classical.byContradiction
    intro no
    apply u
    intro e he or
    apply Nat.le_of_not_gt
    intro lt
    have m : e ∈ usable G U T := List.mem_filter.mpr ⟨he,decide_eq_true lt⟩
    apply no
    refine ⟨[e],?_,Nat.le_refl _,by simpa using m⟩
    rcases or with rfl|rfl
    · exact .step _
    · exact .flip (.step (b,a))
  | flip _ ih =>
    obtain ⟨q,w,u,b⟩ := ih v l
    exact ⟨q,.flip w,u,b⟩
  | @join x y z p r _ _ ih jh =>
    rw [List.length_append,appMass] at l
    obtain ⟨a,aa,al,az⟩ := ih (fun e m => v e (List.mem_append_left _ m)) (by omega)
    obtain ⟨b,bb,bl,bz⟩ := jh (fun e m => v e (List.mem_append_right _ m)) (by omega)
    exact ⟨a++b,.join aa bb,by simp only [List.length_append];omega,fun e m =>
      (List.mem_append.mp m).elim (az e) (bz e)⟩

theorem passage {e : V × V} (p : Near (Adj G) (barrier G U T H) H e) :
    AtMost id (usable G U T) H e := by
  obtain ⟨l,t,v,b⟩ := p
  obtain ⟨q,u,r,z⟩ := openPath t v b
  exact ⟨q,u,by omega,z⟩
end Coordinate
