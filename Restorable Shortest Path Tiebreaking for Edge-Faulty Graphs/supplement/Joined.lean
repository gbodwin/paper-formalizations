import Schedule
import Coordinates
import RestorableShortestPaths.Startup
namespace CheckJoined
open RestorableShortestPaths Distributed Local Discovery Truncated Blocks Preorder DeliveryBudget
variable {n m c w σ D : Nat} {G : Graph (Fin n)} {P : Neighbors n} {ids : Fin n → Nat}

def clause₂ (G : Graph (Fin n)) (P : Neighbors n) (S : Finset (Fin n))
    (c D i : Nat) (e : Fin n ≃ Fin n) (edge : Fin m → Arc (Fin n)) :=
  let U := S.map e.toEmbedding
  let T := neighborImage P e
  let j := pipeline n U.card (2*2^i) 2
  let v := fun z : Tape₂ n m c U.card => PortExecution.outputs₂ T edge c j U z
  (∀ (z : Tape₂ n m c U.card) x y,
    let words := all₂ T edge (2*2^i) U z (e x) (e y)
    expense i+postElection (2^i)+2*2^i+words.length ≤
      36*D+3+160*units U.card 2 (root n U.card 2)*(roundsLog n c)^3 ∧
    ∀ b, some b ∈ words → b.length ≤ allowance n c) ∧
  Usually n c (fun z =>
    let E := oldEdges e (accepted T (v z))
    Result G S 2 U.card 2 edge₂ E ∧ Known P (fun x y => v z (e x) (e y)) E)

def clause₃ (G : Graph (Fin n)) (P : Neighbors n) (S : Finset (Fin n))
    (c D i : Nat) (e : Fin n ≃ Fin n) (edge : Fin m → Arc (Fin n)) :=
  let U := S.map e.toEmbedding
  let T := neighborImage P e
  let j := pipeline n U.card (2*2^i) 8
  let v := fun z : Tape₃ n m c U.card => PortExecution.outputs₃ T edge c j U z
  (∀ (z : Tape₃ n m c U.card) x y,
    let words := all₃ T edge (2*2^i) U z (e x) (e y)
    expense i+postElection (2^i)+2*2^i+words.length ≤
      40*D+3+25000*units U.card 8 (root n U.card 8)*(roundsLog n c)^6 ∧
    ∀ b, some b ∈ words → b.length ≤ allowance n c) ∧
  Usually n c (fun z =>
    let E := oldEdges e (accepted T (v z))
    Result G S 3 U.card 8 edge₃ E ∧ Known P (fun x y => v z (e x) (e y)) E)

theorem check (hp : Input G P) (hc : Connected G) (hd : Diameter G D) (hn : 2 ≤ n)
    (hi : Function.Injective ids) (hw : ∀ x, ids x < 2^w) (hw' : 0 < w)
    (S : Finset (Fin n)) (hs : 0 < S.card) (c : Nat) :
    ∃ i o, Elected G P ids D w i o ∧
      (∀ v, CheckedStartup.count P ids (flood P ids (2^i) v) (2^i)
        (fun u => decide (u ∈ S)) v = S.card) ∧
      ∃ e : Fin n ≃ Fin n, (S.map e.toEmbedding).card = S.card ∧
        (∀ v, localNames P ids (flood P ids (2^i) v) (2^i) v =
          (n,(e v).val,(P v).map (fun u => (e u).val))) ∧
        ∃ m, ∃ edge : Fin m → Arc (Fin n), Presentation (rename G e) (List.ofFn edge) ∧
          clause₂ G P S c D i e edge ∧ clause₃ G P S c D i e edge := by
  obtain ⟨i,o,he,hr,hcensus,_⟩ := CheckedStartup.startup hp hc hd hn hi hw hw'
  obtain ⟨e,hnames⟩ := names hp hi he.reached
  obtain ⟨m,edge,h⟩ := indexed (rename G e)
  have hu : 0 < (S.map e.toEmbedding).card := by simpa only [Finset.card_map] using hs
  obtain ⟨h₂,h₃⟩ := PortExecution.preserver h (input_rename hp e) hn
    (connected_rename hc e) (diameter_rename hc he.bound e) hu c
  have hh := he.size
  have hsn : (S.map e.toEmbedding).card ≤ n := by simpa only [Fintype.card_fin] using (S.map e.toEmbedding).card_le_univ
  refine ⟨i,o,he,hcensus S,e,Finset.card_map _,fun v => by rw [he.chosen,hnames],m,edge,h,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro z x y
    obtain ⟨l,b⟩ := packed₂ hn hu hsn (neighborImage P e) edge (2*2^i)
      (S.map e.toEmbedding) z (e x) (e y)
    exact ⟨by omega,b⟩
  · unfold Preserved₂ at h₂
    refine Usually.mono h₂ ?_
    intro z hz
    exact ⟨CheckCoordinates.result (G := G) e S _ hz.2,
      CheckCoordinates.notices (P := P) e _ _ (accepted_known (input_rename hp e) _)⟩
  · intro z x y
    obtain ⟨l,b⟩ := packed₃ hn hu hsn (neighborImage P e) edge (2*2^i)
      (S.map e.toEmbedding) z (e x) (e y)
    exact ⟨by omega,b⟩
  · unfold Preserved₃ at h₃
    refine Usually.mono h₃ ?_
    intro z hz
    exact ⟨CheckCoordinates.result (G := G) e S _ hz.2,
      CheckCoordinates.notices (P := P) e _ _ (accepted_known (input_rename hp e) _)⟩

#print axioms check
end CheckJoined
