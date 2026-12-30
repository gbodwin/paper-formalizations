import Alignment
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

abbrev Graph (V : Type) := V → V → Nat → Prop

inductive Trip (G : Graph V) : V → V → Nat → Nat → Prop
| stay (x : V) : Trip G x x 0 0
| go {x y z : V} {c d m : Nat} : G x y c → Trip G y z d m → Trip G x z (c+d) (m+1)

variable {G : Graph V}
theorem append {d : Nat} (h : Trip G x y c m) (g : Trip G y z d k) :
    Trip G x z (c+d) (m+k) := by
  induction h with
  | stay => simpa using g
  | go e _ ih =>
    rw [Nat.add_assoc,Nat.succ_add]
    exact .go e (ih g)

def Valid (G : Graph V) (vs : List V) :=
  (∀ ⦃x y c⦄, G x y c → x ∈ vs ∧ y ∈ vs ∧ x ≠ y ∧ 0<c) ∧
  (∀ ⦃x y c d⦄, G x y c → G x y d → c=d)

def boost (G : Graph V) (S : List (V × V)) : Graph V :=
  fun x y c => G x y c ∨ ((x,y) ∈ S ∧ ∃ m, Trip G x y c m)

/-- Necessary guarantee for a universal exact hopset bound on weighted digraphs.
Even arbitrary original walks can price shortcut edges, a relaxation. -/
def EH (n p H : Nat) :=
  ∀ (V : Type) (vs : List V) (G : Graph V), vs.Nodup → vs.length = n → Valid G vs →
  ∃ S : List (V × V), S.length ≤ p ∧ ∀ ⦃x y c m⦄, Trip G x y c m →
    ∃ d l, d ≤ c ∧ l ≤ H ∧ Trip (boost G S) x y d l

noncomputable def rate (A : P → P → Prop) (ps : List P) (n : Nat) (r : P) :=
  (n+1)^(pos ps A r)

theorem positive : 0 < rate A ps n r := Nat.pow_pos (by omega)

theorem costly (o : Strict A) (mem : r ∈ ps) (e : A r q) :
    rate A ps n r * n < rate A ps n q := by
  have le : pos ps A r + 1 ≤ pos ps A q :=
    strict (fun _ _ h => o.trans _ _ _ h e) mem (o.irr _) e
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega : 0 < n+1) le)
  rw [Nat.pow_succ]
  exact Nat.mul_lt_mul_of_pos_left (by omega) positive

def graph (E : Edge P V) (A : P → P → Prop) (ps : List P) (n : Nat) : Graph V :=
  fun x y c => ∃ r, NextEdge E r x y ∧ c = rate A ps n r

theorem valid (D : Data E s ps vs) (o : Strict A) (safe : Separated E A) :
    Valid (graph E A ps vs.length) vs := by
  constructor
  · rintro x y c ⟨r,e,rfl⟩
    obtain ⟨a,b⟩ := D.sys.support e.1
    exact ⟨D.col _ a,D.col _ b,fun eq => D.sys.irr (eq ▸ e.1),positive⟩
  rintro x y c d ⟨r,e,rfl⟩ ⟨q,u,rfl⟩
  rw [owner o safe e.1 u.1]

theorem segment (D : Data E s ps vs) (e : E r x y)
    (bound : ix E s r y ≤ ix E s r x + k) :
    ∃ c m, Trip (graph E A ps n) x y c m ∧
    rate A ps n r * ix E s r x + c = rate A ps n r * ix E s r y := by
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    by_cases split : ∃ z, E r x z ∧ E r z y
    · obtain ⟨z,h,g⟩ := split
      have l := D.rise h
      have t := D.rise g
      obtain ⟨c,i,u,a⟩ := ih (ix E s r z - ix E s r x) (by omega) h (by omega)
      obtain ⟨d,j,v,b⟩ := ih (ix E s r y - ix E s r z) (by omega) g (by omega)
      exact ⟨_,_,append u v,by rw [← Nat.add_assoc,a,b]⟩
    have step : NextEdge E r x y := ⟨e,split⟩
    exact ⟨_,_,.go ⟨r,step,rfl⟩ (.stay y),by rw [unit D step,Nat.mul_succ,Nat.add_zero]⟩

def Low (E : Edge P V) (A : P → P → Prop) (s : Rows P V) (n : Nat)
    (r : P) (i : Nat) (x : V) :=
  n ≤ i ∨ ∃ z, inc s r z ∧ ix E s r z ≤ i ∧ Prior E A r z x

theorem start (m : inc s r x) : Low E A s n r (ix E s r x) x :=
  .inr ⟨x,m,Nat.le_refl _,.same⟩

theorem readLow (D : Data E s ps vs) (safe : Separated E A)
    (m : inc s r x) (h : Low E A s vs.length r i x) : ix E s r x ≤ i := by
  rcases h with top|⟨z,mz,le,w⟩
  · exact Nat.le_trans (Nat.le_of_lt (Time.Nest.room D m)) top
  apply Nat.le_of_not_gt; intro bad
  have lt := Nat.lt_of_le_of_lt le bad
  rcases D.compareIx mz m (Nat.le_of_lt lt) with eq|e
  · subst z; omega
  exact safe e w

end Bridge.Clean.Hop
