import Spanning.Client
import Spanning.LevelResponse
import Spanning.GeneralReady
import Spanning.KStable
import Spanning.OutOptional

namespace Spanning.Adaptive
open Adjacency
variable {n : ℕ} {I : Input n} {H : Graph (Vertex n)} {m : Mode}

theorem reader {D : Type} {q : Reader n D} {s : D} {c k : ℕ}
    (a : Adjacency.Answers q s I H) (t : Fast q s c k) :
    Works I H (pair (q.ordinary s I.adj) (q.promised s)) (time n c k) :=
  paired fun u v => ⟨a.1 u v,a.2 u v,(t u v).1,(t u v).2 _⟩

theorem certificate {k : ℕ} {ds : List (RAM.Local n)} (h : CertRead.always I k ds) :
    ∃ H ⊆ I.graph, Works I H
      (pair ((CertRead.reader n).ordinary ds I.adj) ((CertRead.reader n).promised ds))
      (k*(10*Nat.clog 2 n+13)+3) := by
  obtain ⟨_,_,⟨H,s,a⟩,t⟩ := h
  refine ⟨H,s,paired fun u v => ⟨a.1 u v,a.2 u v,?_,(t u v).2 _⟩⟩
  exact (t u v).1.trans (by omega)

theorem regular {q : Regular.Query n} (h : Regular.Decodes m I q H) :
    Works I H (pair (Regular.ordinary m q I) (Regular.promised m q)) (15*height n+24) := by
  apply paired
  intro u v
  obtain ⟨a,b,c,d⟩ := h.2 u v
  exact ⟨a,b,c.trans (by omega),d⟩

theorem general {q : Option (GeneralRead.Code n)} (h : GeneralRead.Checks m I q H) :
    Works I H (pair (GeneralRead.full m q I) (GeneralRead.edgeOnly m q))
      ((Nat.clog 2 n+1)*(20*height n+45)+9) := by
  apply paired
  intro u v
  obtain ⟨a,b,c,d⟩ := h.2 u v
  exact ⟨a,b,by omega,by omega⟩

theorem higher {q : Option (Levels.Index n)} (h : Levels.Answers I q H) :
    Works I H (pair (Levels.fullResponse q I) (Levels.edgeResponse q)) (10*height n+27) := by
  apply paired
  intro u v
  obtain ⟨a,b,c,d⟩ := h.2 u v
  exact ⟨a,b,c.trans (by omega),d⟩

theorem alternate {d : ℕ} (hn : 2 ≤ n) (z : Out.SeedFor I d) :
    let q := (Out.obtainOracle I d z).val
    Works I (Out.accepted I q)
      (pair ((Out.optional n).ordinary q I.adj) ((Out.optional n).promised q)) (time n 12 1) := by
  intro q
  apply reader (Out.every_oracle hn z).2.2.1
  intro u v
  have c := Memory.CPU.lookup_eq n
  unfold Memory.CPU.lookupCost height at c
  cases (Out.obtainOracle I d z).val <;> simp only [Out.optional,withMatrix,readSSS,time,pow_one,height] <;>
    constructor <;> omega

end Spanning.Adaptive
