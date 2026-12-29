prelude
import Round38
namespace Branch38
open JointCover Sample
variable {X Y : Type} {l : List X} {P : X → Prop} {Q : Y → Prop}
    {D E a b : Nat} {next : X → List Y}

theorem changeDen (h : risk l P a D) (hd : 0 < D) (le : a*E ≤ b*D) : risk l P b E := by
  refine ⟨h.1,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right E h.2)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ le

theorem total (h : ∀ x, 0 < (next x).length) (hp : 0 < l.length) :
    0 < (thenDraw l next).length := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hp
  obtain ⟨p,d⟩ := multiple (l := l) (next := next) (fun x _ => h x)
  rw [thenDraw,List.length_flatMap]
  apply Nat.lt_of_lt_of_le _ (summand hx (fun x => (repeatTo (width next l) (next x)).length))
  rw [size (d x hx)]
  exact p

theorem combine (h : risk l P a D) (hd : 0 < D) (he : 0 < E)
    (live : ∀ x, 0 < (next x).length)
    (ok : ∀ x, P x → risk (next x) Q b E) :
    risk (thenDraw l next) Q (a*E+b*D) (D*E) :=
  joint (changeDen h hd (by exact Nat.le_of_eq (by ac_rfl : a*(D*E) = a*E*D)))
    (fun x _ => live x) (fun x _ hx => changeDen (ok x hx) he (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))

end Branch38
namespace Event38
open LocalGraph JointCover Fabric PairLaw Branch38
variable {U F : Type} [DecidableEq U] [DecidableEq F] {n W a T L c N j P Q B S : Nat}
    {phys : F → U × U} {v : V n → U} {G : List F}
    {solve : State n → List (Answer n U F)}

def stage (phys : F → U × U) (v : V n → U) (G : List F) (L c : Nat)
    (solve : State n → List (Answer n U F)) (f : State n) :=
  fallback (f,[]) (thenDraw (solve f) (result phys v G L c f))

def run (phys : F → U × U) (v : V n → U) (G : List F) (L c P Q : Nat)
    (solve : State n → List (Answer n U F)) :=
  thenDraw (ER n P Q) (stage phys v G L c solve)

def Solver (phys : F → U × U) (v : V n → U) (G : List F) (W L c N B S : Nat)
    (solve : State n → List (Answer n U F)) :=
  ∀ f : State n, Fits f W → risk (solve f) (Valid phys v G L c N f) B S

theorem section52 (w : Window n N W a T P Q)
    (nd : G.Nodup) (mg : 0 < G.length) (inj : ∀ x y, v x = v y → x = y)
    (host : Feasible phys v G W L c) (hc : 0 < c) (hj : 400*j ≤ c)
    (hs : 0 < S) (sol : Solver phys v G W L c N B S solve) :
    risk (run phys v G L c P Q solve) (Complete phys v G W a T L c)
      (1*(S*2^j)+(B*2^j+G.length*S)*N^5) (N^5*(S*2^j)) := by
  have hn := Nat.lt_of_lt_of_le w.pos w.order
  have pow : 0 < 2^j := Nat.pow_pos (by decide)
  apply Branch38.combine (virtual w) (Nat.pow_pos hn) (Nat.mul_pos hs pow) (fun _ => live _ _)
  intro f h
  have valid := sol f h.high
  have hp := total (next := result phys v G L c f) (fun _ => live _ _) valid.1
  unfold fallback
  simp only [Nat.ne_of_gt hp,↓reduceIte]
  exact Branch38.combine valid hs pow (fun _ => live _ _)
    (fun _ ok => conditional h ok nd mg hn inj host hc hj)

theorem simultaneous (w : Window n N W a T P Q)
    (nd : G.Nodup) (mg : 0 < G.length) (inj : ∀ x y, v x = v y → x = y)
    (host : Feasible phys v G W L c) (hc : 0 < c) (hj : 400*j ≤ c)
    (hg : G.length*N^5 ≤ 2^j) (sol : Solver phys v G W L c N B (N^5) solve) :
    risk (run phys v G L c P Q solve) (Complete phys v G W a T L c) (1+(B+1)) (N^5) := by
  have hn := Nat.lt_of_lt_of_le w.pos w.order
  apply joint (virtual w) (fun _ _ => live _ _)
  intro f _ h
  have valid := sol f h.high
  have hp := total (next := result phys v G L c f) (fun _ => live _ _) valid.1
  unfold fallback
  simp only [Nat.ne_of_gt hp,↓reduceIte]
  exact joint valid (fun _ _ => live _ _)
    (fun _ _ ok => changeDen (conditional h ok nd mg hn inj host hc hj)
      (Nat.pow_pos (by decide)) (by rw [Nat.one_mul]; exact hg))

omit [DecidableEq F] in
theorem simpleBudget (hn : 0 < N) (hg : G.length ≤ N*N) :
    G.length*N^5 ≤ 2^(LocalGraph.bits N) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ hg)
  rw [← Nat.pow_two,← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right hn (by decide)) (Nat.le_of_lt (LocalGraph.power N))
end Event38
