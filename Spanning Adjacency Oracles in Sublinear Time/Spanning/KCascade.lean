import Spanning.KLayer

namespace Spanning.CertRead
open Finset Sampling Sampling.Machine State Memory Memory.Register Memory.Bounds
variable {n L R R₀ k t : ℕ} {I : Input n} {o : Order n} {A B : Type}
  {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}

theorem remaining_cons (G : Graph (Vertex n)) (s : State (Vertex n)) (ss : List (State (Vertex n))) :
    remaining G (s::ss) = remaining G ss \ output (remaining G ss) s := by
  ext e
  by_cases q : s.query e = true
  · simp [remaining,output,q]
  · simp [remaining,output,q]

def build (I : Input n) (o : Order n) (L R j : ℕ) :
    ℕ → ℕ → List (RAM.Local n) → Dice (List (RAM.Local n))
| 0, _, ds => .done ds
| k+1, t, ds =>
  stage I o ds L ((t+1)*R) j (fun d => build I o L R j k (t+1) (d::ds))
    (n+L) (beginStage I o L)

theorem build_sim (h : Limits n L R₀) (old : Linked n ds ss)
    (I : Input n) (o : Order n) (R j k t : ℕ) (p : List (RAM.Local n) → B → Prop)
    (post : List (RunState (Vertex n)) → Dice B)
    (finish : ∀ ds' (zs : List (RunState (Vertex n))), Linked n ds' (zs.reverse.map RunState.cur ++ ss) →
      Coupled p (.done ds') (post zs)) :
    Coupled p (build I o L R j k t ds)
      (cascade I.graph L R j k t (remaining I.graph ss) post) := by
  induction k generalizing ds ss t post with
  | zero => exact finish _ [] old
  | succ k ih =>
    rw [build,cascade,show Fintype.card (Vertex n) = n from Fintype.card_fin _]
    apply stage_sim h old _ _ _ _ _ _ (start_rel h I o)
    intro d z link
    rw [← remaining_cons]
    apply ih link
    intro ds' zs done
    apply finish
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append] using done

theorem exact_build (h : Limits n L R₀) (I : Input n) (o : Order n) (R j k : ℕ) :
    Coupled (fun ds (zs : List (RunState (Vertex n))) => Linked n ds (zs.reverse.map RunState.cur))
      (build I o L R j k 0 []) (experiment I.graph L R j k) := by
  have rem : remaining I.graph [] = I.graph := by ext; simp [remaining]
  unfold experiment
  have q := build_sim h Linked.nil I o R j k 0
    (fun ds (zs : List (RunState (Vertex n))) => Linked n ds (zs.reverse.map RunState.cur)) Dice.done
    (fun _ _ ok => Coupled.done (by simpa using ok))
  rw [rem] at q
  exact q

end Spanning.CertRead
