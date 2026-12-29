prelude
import Embed47
namespace Duo47
open JointCover LocalGraph Event38 ClusterLaw Branch38 Fabric

theorem map_risk {X Y : Type} {P : X → Prop} {Q : Y → Prop} {g : X → Y}
    {xs : List X} {b D : Nat} (h : risk xs P b D) (ok : ∀ x, P x → Q (g x)) :
    risk (xs.map g) Q b D := by
  refine ⟨by rw [List.length_map];exact h.1,?_⟩
  rw [List.length_map]
  apply Nat.le_trans _ h.2
  apply Nat.mul_le_mul_right
  rw [Sample.count,mapMass,Sample.count]
  apply mono
  intro x _
  by_cases hx : P x
  · simp [ok x hx]
  · rw [Sample.yes hx];exact Bits46.unit_bound _

variable {J U F : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
 {n : J → Nat} {v : ∀ i, V (n i) → U} {S : J → U → Bool} {phys : F → U × U}
 {G : List F} {js : List J} {q h W a T N L c k j B : Nat} {f : Draw n}

structure Solvers (n : J → Nat) (U F : Type) where
  own : ∀ i, State (n i) → List (Counters (E (n i)) U F)
  shared : Draw n → List (Counters (Tag n) U F)

def capped (js : List J) (W : Nat) (f : Draw n) :=
  js.all fun i => Bits46.gate W (f i)

def ownLaw (phys : F → U × U) (v : ∀ i, V (n i) → U) (G : List F)
    (L c k : Nat) (s : Solvers n U F) (f : Draw n) (i : J) :=
  embedLaw (Pad.via (v i) id) phys (graph (f i)) G L c k (s.own i (f i))

def sharedLaw (phys : F → U × U) (v : ∀ i, V (n i) → U) (G : List F) (js : List J)
    (L c q k : Nat) (s : Solvers n U F) (f : Draw n) :=
  embedLaw (ends v) phys (labels js f) G L (2*q*c) k (s.shared f)

def ownAll (phys : F → U × U) (v : ∀ i, V (n i) → U) (G : List F) (js : List J)
    (L c k : Nat) (s : Solvers n U F) (f : Draw n) :=
  product (X := fun i => E (n i) → List F) (fun _ _ => []) (ownLaw phys v G L c k s f) js

def pairDraw (phys : F → U × U) (v : ∀ i, V (n i) → U) (G : List F) (js : List J)
    (L c q k W : Nat) (s : Solvers n U F) (f : Draw n) :=
  if capped js W f then
    fallback (fun _ => []) (thenDraw (ownAll phys v G js L c k s f)
      (fun p => (sharedLaw phys v G js L c q k s f).map (pieces G f p)))
  else [fun _ => []]

structure Contract (phys : F → U × U) (v : ∀ i, V (n i) → U) (G : List F) (js : List J)
    (L c q W N B : Nat) (s : Solvers n U F) : Prop where
  own : ∀ i ∈ js, ∀ u : State (n i), Fits u W →
    risk (s.own i u) (ok (Pad.via (v i) id) phys (graph u) G L c N) B (N^5)
  shared : ∀ f, capped js W f = true →
    risk (s.shared f) (ok (ends v) phys (labels js f) G L (2*q*c) N) B (N^5)

structure Setup (phys : F → U × U) (v : ∀ i, V (n i) → U) (G : List F) (js : List J)
    (S : J → U → Bool) (q h W L c N k j : Nat) : Prop where
  geo : ClusterLaw.Geometry phys G js v S q h 1
  inj : ∀ i ∈ js, ∀ x y, v i x = v i y → x = y
  host : Pad.AllShort phys G h W L c
  nd : G.Nodup
  mg : 0 < G.length
  hn : 0 < N
  hc : 0 < c
  hq : 0 < q
  hj : 400*j ≤ c
  hg : G.length*N^5 ≤ 2^j
  hk : N^5 ≤ 2^k

variable {s : Solvers n U F}
theorem own_success (r : Setup phys v G js S q h W L c N k j)
    (sol : Contract phys v G js L c q W N B s)
    (ready : allReady js W a T f) :
    risk (ownAll phys v G js L c k s f)
      (fun p => ∀ i ∈ js, Mapped phys (v i) G (f i) L (round c) (p i))
      (js.length*(B+2)) (N^5) := by
  apply together (ok := fun i => Mapped phys (v i) G (f i) L (round c))
  intro i hi
  have fit := (ready i hi).high
  apply solve_once r.mg r.hn r.hc r.hj r.hg r.hk (simple _) _ _ (sol.own i hi _ fit)
  · intro e he eq
    exact Nat.ne_of_lt (edge_order he).1 (congrArg Fin.val (r.inj i hi _ _ eq))
  · exact byShort (r.inj i hi) (r.geo.diameter i hi) (r.host _ _) _ fit

theorem shared_success (r : Setup phys v G js S q h W L c N k j)
    (sol : Contract phys v G js L c q W N B s)
    (order : ∀ i ∈ js, n i ≤ N) (ready : allReady js W a T f) :
    risk (sharedLaw phys v G js L c q k s f)
      (Embeds (ends v) phys (labels js f) G L (round (2*q*c))) (B+2) (N^5) := by
  have cov := cover r.geo order ready
  have le : c ≤ 2*q*c := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) r.hq)
  have cap : capped js W f = true := List.all_eq_true.mpr
    fun i hi => Bits46.gate_iff.mpr (ready i hi).high
  apply solve_once r.mg r.hn (Nat.lt_of_lt_of_le r.hc le) (Nat.le_trans r.hj le)
    r.hg r.hk cov.unique _ _ (sol.shared f cap)
  · intro z hz
    obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    intro eq
    exact Nat.ne_of_lt (edge_order he).1 (congrArg Fin.val (r.inj i hi _ _ eq))
  · apply Batch.scale r.host q _ _ _ cov.unique _ (JointCover.budget cov.overlap cov.degree)
    intro z hz
    obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
    exact cov.short i hi _ hz
end Duo47
