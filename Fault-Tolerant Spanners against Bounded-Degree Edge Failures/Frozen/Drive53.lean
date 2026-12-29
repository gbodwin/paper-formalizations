prelude
import Law53
namespace Repair52
open JointCover Coordinate Event38 Select49 Prose51 Duo47 Branch38 ClusterLaw Corrected
variable {u x N t D W f q β : Nat}
  {G K input : List (LocalGraph.E N)} {J : Type} [DecidableEq J]
  {js : List J} {ts : J → List (Fin N)}

abbrev Graph (N : Nat) := List (LocalGraph.E N)
abbrev Picker (N : Nat) := Graph N → List (List (Fin N))

def choices (D β u x : Nat) (G : Graph N) (cs : List (List (Fin N))) :=
       ∃ q, 0<q ∧ q≤limit N u x ∧ q^(β*u)≤N ∧
         Padded G (List.finRange cs.length) cs.get q ∧ Short G cs.get (List.finRange cs.length) (D*u)

def Valid (pick : Picker N) (D β u x : Nat) := ∀ G, choices D β u x G (pick G)

theorem available (z : Scale N t (threshold N 1 D) u x) (ch : mode D β) :
    ∃ pick : Picker N, Valid pick D β u x := by
  unfold Valid
  refine (Classical.skolem (p:=choices D β u x)).mp ?_
  intro G
  obtain ⟨q,pq,hq,lim,cs,pad,dia⟩ := construct z ch G
  have hβ : 0<β := by unfold mode at ch;omega
  have pu : 0<u := by have := z.two;omega
  have n : q≤N := Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos hβ pu)) _) lim
  exact ⟨cs,q,pq,Nat.le_min.mpr ⟨n,hq⟩,lim,pad,dia⟩

def safe (ys : List (Graph N)) := if ys.length=0 then [[]] else ys

theorem positive (ys : List (Graph N)) : 0<(safe ys).length := by
  unfold safe;split <;> simp_all [Nat.pos_iff_ne_zero]

def driver (input : Graph N) (pick : Picker N) (D u W : Nat) : Nat → Graph N → Graph N → List (Graph N)
  | 0, _, _ => [[]]
  | fuel+1, G, K =>
    let cs := pick G
    thenDraw (attempt input K G (List.finRange cs.length) cs.get D u W) fun r =>
      match r with
      | .inl S => safe (driver input pick D u W fuel (avoid G S) (K++S))
      | .inr Y => [Y]

theorem adaptive (z : Scale N t (threshold N 1 D) u x)
    (hn : 0<N) (pd : 0<D) (pf : 1≤f) (fn : f≤N) (lw : f*x^10≤W) (up : W≤f*(x+1)^10)
    {pick : Picker N} (valid : Valid pick D β u x)
    (nd : input.Nodup) (fuel : Nat)
    (book : Book id input G K (LocalGraph.vs N) (D*u) (20*u) (x+1) (limit N u x*W))
    (ng : G.Nodup) (loop : ∀ e ∈ G, e.1≠e.2) (more : G.length < fuel) :
    risk (driver input pick D u W fuel G K) (Goal input f t D) (fuel*(N*N*2)) (N^5) := by
  induction fuel generalizing G K with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨q,pq,hq,_,pad,dia⟩ := valid G
    rw [driver,Nat.succ_mul,Nat.add_comm (fuel*_)]
    apply Branch38.joint (law z hn pd pf fn lw up book nd ng loop pad dia pq hq)
    · rintro (S|Y) _
      · exact positive _
      · exact Nat.succ_pos _
    · rintro (S|Y) _ h
      · change Pay id G S _ _ _ _ _ at h
        have less := h.2.1
        have a := ih (advance book h (Nat.succ_pos _)) (ng.filter _)
          (fun e he => loop e (avoid_iff.mp he).1) (by omega)
        dsimp only
        rw [safe,ite_eq_right (Nat.ne_of_gt a.1)]
        exact a
      · exact sure h
end Repair52
