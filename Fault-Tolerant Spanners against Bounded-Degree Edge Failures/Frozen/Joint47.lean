prelude
import Simultaneous47
namespace Duo47
open JointCover LocalGraph Event38 ClusterLaw Branch38 Fabric Corrected
variable {J U F : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
 {n : J → Nat} {v : ∀ i, V (n i) → U} {S : J → U → Bool} {phys : F → U × U}
 {G input K : List F} {js : List J} {q h W a T N L c k j B : Nat} {f : Draw n}
 {s : Solvers n U F} {P Q : J → Nat}

def Good (phys : F → U × U) (v : ∀ i, V (n i) → U) (G : List F) (js : List J)
    (S : J → U → Bool) (q W a T L c N : Nat) (H : J → List F) :=
  Service phys G js v W a T L (round c) (round (2*q*c)) N H ∧
  Simultaneous phys js S H (floorLoad W a) (80*T*L) (round (2*q*c)*cost N T)

def graphDraw (n P Q : J → Nat) (js : List J) (k : Nat) :=
  product (X := fun i => State (n i)) (fun _ _ => false)
    (fun i => Bits46.graphLaw (n i) (P i) (Q i) k) js

def run (phys : F → U × U) (v : ∀ i, V (n i) → U) (G : List F) (js : List J)
    (L c q k W : Nat) (P Q : J → Nat) (s : Solvers n U F) :=
  thenDraw (graphDraw n P Q js k) (pairDraw phys v G js L c q k W s)

def loss (r B : Nat) := r*2+(r*(B+2)+(B+2))

theorem conditional (r : Setup phys v G js S q h W L c N k j)
    (sol : Contract phys v G js L c q W N B s)
    (order : ∀ i ∈ js, n i ≤ N) (ready : allReady js W a T f) :
    risk (pairDraw phys v G js L c q k W s f)
      (Good phys v G js S q W a T L c N) (js.length*(B+2)+(B+2)) (N^5) := by
  have localOk := own_success r sol ready
  have sharedOk := shared_success r sol order ready
  have cap : capped js W f = true := List.all_eq_true.mpr
    fun i hi => Bits46.gate_iff.mpr (ready i hi).high
  have pos := total (next := fun p => (sharedLaw phys v G js L c q k s f).map (pieces G f p))
    (fun _ => by rw [List.length_map];exact sharedOk.1) localOk.1
  simp only [pairDraw,cap,↓reduceIte,fallback,Nat.ne_of_gt pos]
  apply joint localOk (fun _ _ => by rw [List.length_map];exact sharedOk.1)
  intro p _ hp
  exact map_risk sharedOk (fun _ hb => ⟨service r.geo order ready r.nd r.inj hp hb,
    simultaneous r.geo order ready hb⟩)

theorem coordinated (r : Setup phys v G js S q h W L c N k j)
    (sol : Contract phys v G js L c q W N B s)
    (win : ∀ i ∈ js, Event38.Window (n i) N W a T (P i) (Q i)) :
    risk (run phys v G js L c q k W P Q s)
      (Good phys v G js S q W a T L c N) (loss js.length B) (N^5) := by
  have gr : risk (graphDraw n P Q js k) (allReady js W a T) (js.length*2) (N^5) :=
    together (ok := fun _ => Ready W a T) fun i hi => Bits46.graph_ok (win i hi) r.hk
  apply joint gr
  · intro f _
    unfold pairDraw
    split
    · exact live ..
    · exact Nat.zero_lt_succ _
  exact fun _ _ => conditional r sol (fun i hi => (win i hi).order)

theorem fdspanner {nodes : List U} {m t fault : Nat}
    (r : Setup phys v G js S q h W L c N k j)
    (sol : Contract phys v G js L c q W N B s)
    (win : ∀ i ∈ js, Event38.Window (n i) N W a T (P i) (Q i))
    (hv : ∀ x, x ∈ nodes) (nd : input.Nodup) (split : Host.Split input K G)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hm : 1 < m) (hn : nodes.length ≤ m^(20*t))
    (hk : fault*(m*(round (2*q*c)*cost N T)) ≤ floorLoad W a)
    (hf : 1 ≤ fault) (hc : 0 < round (2*q*c)*cost N T) (hr : 1 ≤ 80*T*L) :
    risk ((run phys v G js L c q k W P Q s).map fun H => unite input K (js.flatMap H))
      (fun Y => Rounding.result phys input Y fault ((80*T*L)^(40*t+2))
        (K.length + nodes.length*(q*W)*L)) (loss js.length B) (N^5) :=
  map_risk (coordinated r sol win) fun _ ok =>
    stretch r.geo ok.1 hv nd split inj hm hn hk hf hc hr
end Duo47
