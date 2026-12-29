prelude
import Rate52
namespace Repair52
open JointCover Coordinate Event38 Select49 Prose51 Duo47 Branch38 ClusterLaw Corrected
variable {u x N t D W f q : Nat}
  {G K input : List (LocalGraph.E N)} {J : Type} [DecidableEq J]
  {js : List J} {ts : J → List (Fin N)}

def Goal (input : List (LocalGraph.E N)) (f t D : Nat) (Y : List (LocalGraph.E N)) :=
  ∃ b, b^t≤N ∧ Rounding.result id input Y f ((480*D*t^22)^(42*t))
    (N*f*b*factor N 1 D (rho N D))

def Step (input G : List (LocalGraph.E N)) (f t D u x W : Nat)
    (s : Sum (List (LocalGraph.E N)) (List (LocalGraph.E N))) :=
  branch s (fun Z => Pay id G Z (LocalGraph.vs N) (D*u) (20*u) (x+1) (limit N u x*W))
    (Goal input f t D)

def emit (input K G : List (LocalGraph.E N)) (js : List J) (ts : J → List (Fin N))
    (D u : Nat) (g : Draw (order ts)) :=
  changeOut (fun H => unite input K (js.flatMap H))
    (bundle id G (vert ts) js g (D*u) (20*u) (4*L N))

theorem accept (z : Scale N t (threshold N 1 D) u x)
    (hn : 0<N) (pd : 0<D) (pf : 1≤f) (fn : f≤N) (lw : f*x^10≤W) (up : W≤f*(x+1)^10)
    (book : Book id input G K (LocalGraph.vs N) (D*u) (20*u) (x+1) (limit N u x*W))
    (nd : input.Nodup) (ng : G.Nodup)
    (pad : Padded G js ts q) (diam : Short G ts js (D*u))
    (pq : 0<q) (hq : q≤limit N u x)
    (ok : ∀ e ∈ G, ∃ i ∈ chosen js ts W 1, e.1 ∈ ts i ∧ e.2 ∈ ts i)
    (g : Draw (order ts)) (ready : allReady (chosen js ts W 1) (floorLoad W 1) 60 (2*(3*u)) g) :
    Step input G f t D u x W (emit input K G (chosen js ts W 1) ts D u g) := by
  obtain ⟨pw,top,low,high,hops⟩ := weight z (by decide) pf fn lw up
  have pu : 0<u := by have := z.two;omega
  have dx := z.large
  let I := chosen js ts W 1
  have pdm : Short G ts I (D*u) := fun j m => diam j (List.mem_filter.mp m).1
  have ge := Repair52.geo pad ok pdm
  have win := windows pad LocalGraph.mem (LocalGraph.size N) low high hops
  have inj : ∀ i ∈ I, ∀ a b, vert ts i a = vert ts i b → a=b :=
    fun i m _ _ e => Fin.ext ((pad.distinct i (List.mem_filter.mp m).1).getElem_inj.mp e)
  have rt : (LocalGraph.vs N).length*(limit N u x*floorLoad W 1)<2^(4*L N) := by
    rw [LocalGraph.size,one pw];exact rounds (Nat.min_le_left _ _) top
  have fit := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)) (length z.two D)
  have zh := tagged (js:=I) LocalGraph.mem (Nat.succ_pos x) (by omega : 0<20*u)
    (by rw [LocalGraph.size];exact Nat.le_of_lt z.high) ge inj ng
    (fun i hi => (win i hi).order) ready pq hq rt (room z.two hn pw D) fit
  have hq0 := Nat.le_trans hq (Nat.min_le_right _ _)
  have hq' : q≤3*u*(x+1)^3*(x+1)^4 := by
    rw [Nat.mul_assoc,←Nat.pow_add];exact hq0
  have ratioOK := Select49.ratio pw (by decide : 0<1) (by omega : 0<x) lw hq' (gate z hn pw top)
  have wide : 0<span D u := Nat.mul_pos (Nat.pow_pos pu) (Nat.mul_pos pd pu)
  have feePos : 0<fee N W 1 (span D u) :=
    Nat.lt_of_lt_of_le (by unfold LocalGraph.bits;omega) (Nat.le_max_left _ _)
  have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) pq) feePos
  have pc : 0<round (2*q*fee N W 1 (span D u)) := by unfold round;omega
  have pj := costPos N (2*(3*u))
  unfold Step emit
  change branch (changeOut _ (bundle id G (vert ts) I g (D*u) (20*u) (4*L N))) _ _
  cases he : bundle id G (vert ts) I g (D*u) (20*u) (4*L N) with
  | inl S =>
    erw [he] at zh
    change Pay id G S _ _ _ _ (limit N u x*W)
    rw [one pw] at zh;exact zh
  | inr H =>
    erw [he] at zh
    have a := Duo47.stretch (t:=u) ge zh.1 LocalGraph.mem nd book.1 (fun _ _ e => e)
      (by omega : 1<x+1) (by rw [LocalGraph.size];exact Nat.le_of_lt z.high)
      ratioOK pf (Nat.mul_pos pc pj) (Nat.mul_pos (by omega : 0<80*(2*(3*u))) wide)
    rw [LocalGraph.size] at a
    have bp := paid book (Nat.succ_pos _)
    rw [LocalGraph.size] at bp
    obtain ⟨b,hb,l⟩ := Prose51.total z hn (by decide) pw up hq0 (Nat.le_trans bp (size z hn up))
    refine ⟨b,hb,a.1,⟨a.2.1.1,?_⟩,Nat.le_trans a.2.2 l⟩
    intro F nd' hk i j w walk
    obtain ⟨path,trail,len,sub⟩ := a.2.1.2 F nd' hk i j w walk
    exact ⟨path,trail,Nat.le_trans len (Nat.mul_le_mul_left _ (Prose51.stretch z.two z.le pd)),sub⟩
end Repair52
