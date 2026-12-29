import SymRead
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}

variable {e : Env}
def cell := bin .minus (loadM 5 1 false)
  (bin .mul (bin .mul (loadV 5 0 .i) (loadV 5 0 .j)) (loadM 5 1 true))
def cellTime (n w : ℕ) :=
  let m := timeM n w 5 1
  let y := timeV n w 5 0
  binTime m (binTime (binTime y y) m)
def entry (A : MatrixQ n) (z : DistQ n) (F : MatrixQ n) (p : Fin n × Fin n) :=
  Expr.binary .minus (.lit (A p)) (.binary .mul (.binary .mul (.lit (z p.1)) (.lit (z p.2))) (.lit (F p)))
def diff (A : MatrixQ n) (z : DistQ n) (F : MatrixQ n) : MatrixQ n :=
  fun p => A p - z p.1*z p.2*F p
theorem rawEntry {r : Bank} {i l : Fin n} (h : Ready n r)
    (hm : e.mem = pair w j τ z A F) (hi : Ref r .i i) (hl : Ref r .j l) :
    Builds r e w cell (cellTime n w) (entry A z F (i,l)) := by
  have a := loadMT (s:=prefixData j τ z) (t:=Compact.matrix F) (A:=A) (w:=w)
    (a:=5) (d:=1) (far:=false) h (by rw [hm,array,Compact.matrix_eq];rfl)
    (by simp [prefixData,Orbit.fields,Addr.row,posM];omega) hi hl
  have v := loadMT (s:=prefixData j τ z ++ Compact.matrix A) (t:=[]) (A:=F) (w:=w)
    (a:=5) (d:=1) (far:=true) h (by
      rw [hm,array,pair,← Compact.matrix_eq];simp [prefixData,Orbit.input,table])
    (by simp [prefixData,Orbit.fields,Addr.row,posM,Compact.matrix_len];omega) hi hl
  have u : e.mem = table w (Orbit.fields n j τ) ++ (vcode w z ++ table w (Compact.matrix A ++ Compact.matrix F)) := by
    rw [hm,pair,← Compact.matrix_eq,← Compact.matrix_eq]
    simp [Orbit.input,vcode,table]
  have c := loadVT (a:=5) (d:=0) h u (by simp [Orbit.fields]) hi
  have d := loadVT (a:=5) (d:=0) h u (by simp [Orbit.fields]) hl
  exact Builds.binT .minus a (Builds.binT .mul (Builds.binT .mul c d) v)
def tileTicks (n w : ℕ) := tileCost n w (cellTime n w)
theorem diffT (ha : WL.Sized b A) (hz : WL.Sized b z)
    (hf : WL.Sized b F) (j : ℕ) (τ : ℚ) :
    let w := precision n b
    let m := pair w j τ z A F
    (exec (tile cell)).Runs (tileTicks n w) (n,m,[],[]) (n,m,[],mcode w (diff A z F)) := by
  intro w m
  have sm (p) : WL.Valid b (adjOps n) (entry A z F p) :=
    ⟨⟨ha p,⟨hz p.1,hz p.2⟩,hf p⟩,show 3 ≤ adjOps n by unfold adjOps;omega⟩
  have l := fill (e:=⟨m,[],[]⟩) (a:=cell) (k:=cellTime n w) (entry A z F) sm
    (fun i l t r h f g => rawEntry (A:=A) (F:=F) (z:=z) (w:=w) (j:=j) (τ:=τ)
      (e:=store ⟨m,[],[]⟩ t) h rfl f g)
  apply execT
  simpa only [store,List.append_nil] using! l
end GraphRegularity.Gate.Trial.Symmetric
