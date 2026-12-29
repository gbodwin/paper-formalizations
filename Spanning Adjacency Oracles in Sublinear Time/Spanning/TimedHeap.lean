import Spanning.Physical

namespace Spanning.RAM
open Sampling Sampling.Machine State
variable {n : ℕ} {I : Input n} {m : Machine n} {z : RunState (Vertex n)}
  {K : Type} [Field K] [LinearOrder K]

open Classical in
noncomputable def failure (I : Input n) (o : Order n) (L R j : ℕ) (large : n ≤ 2^L)
    (ε : K) (D U B : ℕ) :
    ℕ → (z : RunState (Vertex n)) → (m : Machine n) → Machine.Valid m I z.cur z.b →
      Heap → ℕ → ℕ → ℕ → ℚ
| 0, _, m, _, H, d, u, _ => if ¬good I ε D U B ⟨H,m.store.names⟩ d u then 1 else 0
| fuel+1, z, m, v, H, d, u, t =>
  if lt : z.b < L then
    if live : (State.pool I.graph z.cur z.b).Nonempty then
      let a := actual v.data.group large live
      a.batch (lengthAt R j z.b) (fun w =>
        let e := first (tests I m z.b) w
        let x := transition m I o z.b e
        failure I o L R j large ε D U B fuel (take z e) x.1 (v.next_ok o lt w)
          (update H e) (d+lengthAt R j z.b) (u+x.2)) t
    else failure I o L R j large ε D U B fuel (advance z) (m.reindex I o z.b)
      (v.rebuild o) H d (u+2*n) t
  else if ¬good I ε D U B ⟨H,m.store.names⟩ d u then 1 else 0

open Classical in
theorem failure_eq (o : Order n) (L R j : ℕ) (large : n ≤ 2^L)
    (ε : K) (D U B fuel : ℕ) (v : Machine.Valid m I z.cur z.b)
    (H : Heap) (d u t : ℕ) (rep : denotes H H.top m.bits (height n))
    (space : H.top+fuel*(height n+1) ≤ B) :
    failure I o L R j large ε D U B fuel z m v H d u t =
    timed I o L R j large (fun x => ¬goodOutput I ε D U x) fuel z m v d u t := by
  induction fuel generalizing z m H d u t with
  | zero =>
    have cap : H.top ≤ B := by omega
    simp only [failure,timed,output_eq rep cap]
  | succ k ih =>
    have cap : H.top ≤ B := by omega
    rw [Nat.succ_mul] at space
    rw [failure,timed]
    by_cases lt : z.b < L
    · rw [dite_eq_left lt,dite_eq_left lt]
      by_cases live : (State.pool I.graph z.cur z.b).Nonempty
      · rw [dite_eq_left live,dite_eq_left live]
        dsimp only
        apply congrArg (fun f => (actual v.data.group large live).batch (lengthAt R j z.b) f t)
        funext w t'
        let e := first (tests I m z.b) w
        have a := update_cost H e
        exact ih (v.next_ok o lt w) (update H e) _ _ t' (update_ok rep I o _ e) (by omega)
      · rw [dite_eq_right live,dite_eq_right live]
        exact ih (v.rebuild o) H _ _ _ rep (by omega)
    · rw [dite_eq_right lt,dite_eq_right lt]
      simp only [output_eq rep cap]

end Spanning.RAM
