import PartCut
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
abbrev Solver := Box Store (Store × Option Store)
variable {F : Solver}
def Accept (F : Solver) (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ) (w s U : ℕ) :=
  ∀ g ∈ requests d,
    let p := Pack.payload w A d g
    F.Runs U p (p,Level.Reply.received (s+1) (asLP L (LP.program A d g)))
open Handoff.Transport (ship shipT)
def get : Box (Option Store) (Option Store) where
  S := Option (ship Symbol).S
  start x := x.map (ship Symbol).start
  step
    | none => none
    | some x => ((ship Symbol).step x).map some
  out
    | none => some none
    | some x => ((ship Symbol).out x).map some
theorem getT (x : Option Store) : get.Runs (Copy.time (x.getD []).length) x x := by
  cases x with
  | none => exact ⟨none,(Within.exactT (.refl _)).mono (Nat.zero_le _),rfl,rfl⟩
  | some t =>
    obtain ⟨y,h,g,a⟩ := shipT t
    have p := h.lift (g:=get.step) some (by intro x y z;simp only [get,z,Option.map_some])
    exact ⟨_,p,by simp only [get,g,Option.map_none],by simp only [get,a,Option.map_some]⟩
def link (F : Solver) : Solver :=
  ship Symbol ▷▷ F ▷▷ (ship Symbol).carry (Option Store) ▷▷ get.route (fun (x,y) => (y,x)) (fun y x => (x,y))
def tariff (n w s U : ℕ) :=
  let k := Copy.time (packet n w)
  Box.join k (Box.join U (Box.join k (Copy.time ((2*n+n^2+1)*(s+1+1)))))
theorem linkT {w : ℕ} (hf : Accept F L A d w s U) :
    Accept (link F) L A d w s (tariff n w s U) := by
  intro g hg
  let p := Pack.payload w A d g
  let o := asLP L (LP.program A d g)
  let r := Level.Reply.received (s+1) o
  have j := shipT p
  rw [show p.length = packet n w from packetSize _ _ _ _] at j
  unfold link
  refine j.seqT ((hf g hg).seqT ((j.keep r).seqT ?_))
  apply Box.wiring _ _ _ p ((getT r).mono (show Copy.time (r.getD []).length ≤ Copy.time ((2*n+n^2+1)*(s+1+1)) by
    unfold Copy.time; gcongr <;> exact answerSize o s)) <;> rfl
end GraphRegularity.Gate.Trial.Partition.Linear
