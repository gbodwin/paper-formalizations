prelude
import Overlap55
namespace Pack55
open JointCover Coordinate Event38 Duo47 Select49 Corrected Branch38 ClusterLaw Prose51 Repair52
variable {u x N t D B W f q b ρ β : Nat}
  {G K input : Graph N}

theorem reduce (z : Scale N t (threshold N B D) u x) (pb : 0<B) :
    Scale N u (threshold N 1 D) u x := by
  have m : Prose51.cap N 1 D ≤ Prose51.cap N B D :=
    by
      have m := Nat.mul_le_mul_left (3*L N)
        (Nat.add_le_add_right (Nat.mul_le_mul_right (span D (L N)) pb) (span D (L N)))
      unfold Prose51.cap
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,Nat.le_trans m (Nat.le_max_right _ _)⟩
  have l : toll N 1 D ≤ toll N B D :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pb)) m)
  have e : threshold N 1 D ≤ threshold N B D := by unfold threshold; omega
  exact ⟨z.two,Nat.le_refl _,Nat.le_trans e z.big,Nat.le_trans (by decide) (terms N 1 D).1,
    z.low,z.high,.inl rfl⟩

def run (G input K : Graph N) (W B u D x : Nat) :=
  let cs := Grow53.concrete D u x G
  finalLaw G input K (measured cs) W B u D (List.finRange cs.length) cs.get

def success (input : Graph N) (f t B D ρ : Nat) (Y : Graph N) :=
  ∃ b, b^t≤N ∧ Rounding.result id input Y f (Transfer54.stretch D t) (N*f*b*Prose51.factor N B D ρ)

theorem packLive (z : Scale N t (threshold N B D) u x) (hn : 0<N)
    (ch : mode D β) (pb : 0<B) (pf : 1≤f) (fn : f≤N)
    (lw : f*x^10≤W) (up : W≤f*(x+1)^10)
    (r : Residual G input K W B u D) (priceK : K.length≤N*f*(x+1)^20*ρ) :
    risk (run G input K W B u D x) (success input f t B D ρ) (N*N*2) (N^5) := by
  let cs := Grow53.concrete D u x G
  obtain ⟨q,pq,hq,lim,pad,dia⟩ := (Grow53.certified (reduce z pb) ch).1 G
  obtain ⟨pq',hq',_,pad'⟩ := Pack55.calibrate pq hq lim pad
  have pd : 0<D := by unfold mode at ch;omega
  have pu : 0<u := by have := z.two;omega
  have pw := (weight z pb pf fn lw up).1
  let Q := measured cs
  have qn : Q≤N := Nat.le_trans hq' (Nat.min_le_left _ _)
  have hQ : Q≤3*u*(x+1)^7 := Nat.le_trans hq' (Nat.min_le_right _ _)
  obtain ⟨b,hb,size⟩ := total z hn pb pw up hQ priceK
  have law := oneShot z hn pb pd pf fn lw up r pad' dia qn pq' hQ size
  have law' := map_risk (g:=id) (Q:=success input f t B D ρ) law (fun _ h => ⟨b,hb,h⟩)
  rw [List.map_id] at law'
  refine weaken law' (Nat.mul_le_mul_right _ ?_)
  let js := List.finRange cs.length
  let I := chosen js cs.get W B
  have sd : Short G cs.get I (D*u) := fun i m => dia i (List.mem_filter.mp m).1
  have geo := Select49.geo pad r.ex (Nat.mul_pos (Nat.pow_pos pu) (Nat.mul_pos pd pu)) r.loop pw pb sd
  have g := orders geo LocalGraph.mem
  rw [LocalGraph.size] at g
  have hβ : 0<β := by unfold mode at ch;omega
  have n : q≤N := Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos hβ pu)) _) lim
  apply Nat.le_trans _ (Nat.le_trans g (Nat.mul_le_mul_left N n))
  change I.length ≤ mass I _
  rw [←Nat.mul_one I.length,←mconst]
  apply mono
  intro i m
  exact Nat.le_trans (Nat.succ_pos _) (of_decide_eq_true (List.mem_filter.mp m).2)
end Pack55

