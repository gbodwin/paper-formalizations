import Spanning.KSeries
import Spanning.KPassCost

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Register Memory.Bounds State Finset
variable {n L R₀ : ℕ} {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}

def cap (n L R j K : ℕ) :=
  setupFee n L + balance L (K*R) j K (n+L) (State.initial (V := Vertex n))

theorem cap_le {n L R j K t u : ℕ} (t1 : t+1 ≤ K) (u1 : u ≤ K) :
    setupFee n L + balance L ((t+1)*R) j u (n+L) (State.initial (V := Vertex n)) ≤
      cap n L R j K := by
  unfold cap balance unitFee sampleFee scanPrice
  gcongr

theorem series_time (h : Limits n L R₀) (old : Linked n ds ss)
    (I : Input n) (o : Order n) (R j k t K : ℕ) (many : t+k ≤ K) (len : ds.length = t) :
    FitsTime L (List (RAM.Local n)) (construct I o L R j k t ds)
      (k*cap n L R j K+4) := by
  induction k generalizing ds ss t with
  | zero =>
    rw [construct,Nat.zero_mul,zero_add]
    exact FitsTime.weaken (.pay (.finish _ 0)) le_rfl
  | succ k ih =>
    rw [construct,Nat.succ_mul k]
    have bill := cap_le (n := n) (L := L) (R := R) (j := j) (K := K) (t := t)
      (u := ds.length) (by omega) (by omega)
    refine FitsTime.weaken (.pay (pass_time h old _ _ _ (k*cap n L R j K+4) ?_
      (start_rel h I o))) (by omega)
    intro d z link
    apply ih link _ (by omega)
    rw [List.length_cons,len]

end Spanning.CertRead
