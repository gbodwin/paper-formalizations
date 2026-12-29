prelude
import Tree
/-! Moving cuts on undirected, unweighted graphs, with vertex demands. -/
namespace Moving
open JointCover Fabric Host
variable {V X : Type} {R : V → V → Prop} {D G : List (V × V)}
    {w : V × V → Nat} {H L h s q A B C : Nat}

/-- A representative for every physical undirected edge suffices.
The inequality for every cover is equivalent to the one for exact enumeration. -/
def Covers (R : V → V → Prop) (G : List (V × V)) :=
  ∀ x y, R x y → (x,y) ∈ G ∨ (y,x) ∈ G

structure Cut (R : V → V → Prop) (H : Nat) (w : V × V → Nat) : Prop where
  sym : ∀ x y, w (x,y) = w (y,x)
  zero : ∀ x, w (x,x) = 0
  cap : ∀ x y, R x y → w (x,y) ≤ H

def ValidArc (R : V → V → Prop) (e : V × V) := e.1 = e.2 ∨ R e.1 e.2

/-- Walk of moved length at most H. Stationary inventory entries may be
discarded. The empty inventory always witnesses a zero distance to oneself. -/
def Near (R : V → V → Prop) (w : V × V → Nat) (H : Nat) (a : V × V) :=
  ∃ l : List (V × V), Trail id a.1 a.2 l ∧ (∀ e ∈ l, ValidArc R e) ∧
    l.length + mass l w ≤ H

noncomputable def sep (R : V → V → Prop) (w : V × V → Nat) (H : Nat) (a : V × V) : Nat := by
  classical
  exact if Near R w H a then 0 else 1

theorem sep_sym (x y : V) : sep R w H (x,y) = sep R w H (y,x) := by
  have aux {a b : V} : Near R w H (a,b) → Near R w H (b,a) := by
    rintro ⟨l,ht,hs,hl⟩
    exact ⟨l,.flip ht,hs,hl⟩
  unfold sep
  split <;> split <;> first | rfl | contradiction | (exfalso; exact ‹¬ Near R w H (x,y)› (aux (by assumption))) | (exfalso; exact ‹¬ Near R w H (y,x)› (aux (by assumption)))

theorem sep_self (x : V) : sep R w H (x,x) = 0 := by
  have h : Near R w H (x,x) := ⟨[],.stay _,by simp,by simp⟩
  simp [sep,h]

def Local (R : V → V → Prop) (h : Nat) (D : List (V × V)) :=
  ∀ a ∈ D, Near R (fun _ => 0) h a

/-- All cut inequalities, in integer form for conductance A/B. -/
def Expansion (R : V → V → Prop) (unit : List (V × V) → Prop) (h s A B : Nat) :=
  ∀ D, unit D → Local R h D → ∀ G, Covers R G → ∀ w, Cut R (s*h) w →
    mass D (sep R w (s*h)) * (s*h) * A ≤ mass G w * B

variable [DecidableEq V]
def loadSide (v : V) (r : Bool) (a : V × V) := hit v (if r then a.2 else a.1)

/-- For every vertex and each direction, the number of units is bounded
by q times the degree, tested against every list covering its neighbors. -/
def DegreeUnit (R : V → V → Prop) (q : Nat) (D : List (V × V)) :=
  ∀ r v, ∀ ns : List V, (∀ y, R v y → y ∈ ns) → mass D (loadSide v r) ≤ q*ns.length

def WeightedUnit (W : V → Nat) (D : List (V × V)) :=
  ∀ r v, mass D (loadSide v r) ≤ W v

def physical (e a : V × V) := hit e a + hit e.swap a

theorem cut_charge {l : List (V × V)} (hc : Cut R H w) (hg : Covers R G)
    (hs : ∀ e ∈ l, ValidArc R e) (hb : ∀ e, mass l (physical e) * A ≤ B) :
    mass l w * A ≤ mass G w * B := by
  let cost := fun e a => physical e a * w e
  have hw : mass l w ≤ mass G (fun e => mass l (cost e)) := by
    rw [swapMass G l cost]
    apply mono
    rintro ⟨x,y⟩ hm
    rcases hs _ hm with he|hr
    · change x = y at he
      rw [he,hc.zero]
      exact Nat.zero_le _
    · rcases hg x y hr with hv|hv
      · apply Nat.le_trans _ (summand hv _)
        apply Nat.le_mul_of_pos_left
        simp [physical,hit]
        omega
      · apply Nat.le_trans _ (summand hv _)
        rw [hc.sym x y]
        apply Nat.le_mul_of_pos_left
        simp [physical,hit]
  apply Nat.le_trans (Nat.mul_le_mul_right A hw)
  rw [← mscale,← mscale]
  apply mono
  intro e _
  unfold cost
  rw [mscale,Nat.mul_comm _ (w e),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hb e)

omit [DecidableEq V] in
theorem separation {l : List (V × V)} {a : V × V} (hl : 2*L ≤ H)
    (ht : Trail id a.1 a.2 l) (hs : ∀ e ∈ l, ValidArc R e) (hlen : l.length ≤ L) :
    sep R w H a * H ≤ mass l w * 2 := by
  unfold sep
  split
  next => simp
  next h =>
    have h' : ¬l.length + mass l w ≤ H := fun hb => h ⟨l,ht,hs,hb⟩
    rw [Nat.one_mul]
    omega

omit [DecidableEq V] in
theorem sum_bound {g : X → V × V} {p : Plan X (V × V)} {J : List X}
    (hl : 2*L ≤ H) (hn : p.map Prod.fst = J)
    (hp : ∀ j ∈ p, Trail id (g j.1).1 (g j.1).2 j.2 ∧
      (∀ e ∈ j.2, ValidArc R e) ∧ j.2.length ≤ L) :
    mass J (fun j => sep R w H (g j)) * H ≤ mass (used p) w * 2 := by
  rw [← hn,mapMass,← mscale,used,mjoin,← mscale]
  apply mono
  intro j hj
  obtain ⟨ht,hs,hb⟩ := hp j hj
  exact separation hl ht hs hb

/-- Congestion at most B/(2A), using physical undirected multiplicities. -/
def Routed (R : V → V → Prop) (D : List (V × V)) (H A B : Nat) :=
  ∃ p : Plan (V × V) (V × V), p.map Prod.fst = D ∧
    (∀ j ∈ p, Trail id j.1.1 j.1.2 j.2 ∧
      (∀ e ∈ j.2, ValidArc R e) ∧ 2*j.2.length ≤ H) ∧
    ∀ e, mass (used p) (physical e) * (2*A) ≤ B

theorem route_to_expansion {unit : List (V × V) → Prop}
    (r : ∀ D, unit D → Local R h D → Routed R D (s*h) A B) :
    Expansion R unit h s A B := by
  intro D hu hd G hg w hw
  obtain ⟨p,hp,hr,hc⟩ := r D hu hd
  have hs : ∀ e ∈ used p, ValidArc R e := by
    intro e he
    obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp he
    exact (hr j hj).2.1 e he
  have ht : mass D (sep R w (s*h)) * (s*h) ≤ mass (used p) w * 2 := by
    rw [← hp,mapMass,← mscale,used,mjoin,← mscale]
    apply mono
    intro j hj
    exact separation (hr j hj).2.2 (hr j hj).1 (hr j hj).2.1 (Nat.le_refl _)
  apply Nat.le_trans (Nat.mul_le_mul_right A ht)
  rw [Nat.mul_assoc]
  exact cut_charge hw hg hs hc

theorem theorem_3_6_part2 {unit : List (V × V) → Prop}
    (bad : ¬Expansion R unit h s A B) :
    ∃ D, unit D ∧ Local R h D ∧ ¬Routed R D (s*h) A B := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply route_to_expansion
  intro D hu hl
  exact Classical.byContradiction (fun nr => no ⟨D,hu,hl,nr⟩)
end Moving
