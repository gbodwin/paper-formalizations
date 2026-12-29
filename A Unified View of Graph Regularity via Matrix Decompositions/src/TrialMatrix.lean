import TrialRead
namespace GraphRegularity.Gate.Trial
open Addr Machine Cost
variable {n b w j : ℕ} {A F : MatrixQ n} {z : DistQ n} {τ : ℚ} {e : Env}
def tile (a : Cmd) := each .i (each .j (a ⋉ .save))
def tileCost (n w k : ℕ) := eachTime n (eachTime n (k+saveTime w (adjOps n)+1))
theorem fill {a : Cmd} {k : ℕ} (f : Fin n × Fin n → Expr)
    (small : ∀ p, WL.Valid b (adjOps n) (f p))
    (h : ∀ (i j : Fin n) (t : Store) (r : Bank), Ready n r → Ref r .i i → Ref r .j j →
      Builds r (store e t) (precision n b) a k (f (i,j))) :
    let w := precision n b
    Runs (tile a) (tileCost n w k) (fresh n) e [] (fresh n)
      (store e (mcode w fun p => (f p).value)) [] := by
  intro w
  unfold tile tileCost mcode
  apply batch (n:=n) (r:=fresh n) .i rfl (by decide) rfl
  intro i x
  rw [vcode_eq]
  apply batch (n:=n) (r:=put (fresh n) .i i.val) .j rfl (by decide) rfl
  intro j y
  have t := ((loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)).set
    .j j.val (by decide) (by decide) (by decide)
  have m := h i j (y++x) _ t ⟨rfl,by decide,by decide⟩ ⟨rfl,by decide,by decide⟩
  simpa only [store,List.append_assoc] using! commit m (small _).1 (small _).2
def prefixData (j : ℕ) (τ : ℚ) (z : DistQ n) := Orbit.fields n j τ ++ Addr.row z
def pair (w j : ℕ) (τ : ℚ) (z : DistQ n) (A F : MatrixQ n) :=
  Orbit.input w j τ z ++ (mcode w A ++ mcode w F)
def weight (u : Reg) := bin .plus (loadV 5 0 u) (bin .div (Orbit.read 1) (Orbit.read 2))
def weightTime (n w : ℕ) := binTime (timeV n w 5 0) (binTime (Orbit.cost w 1) (Orbit.cost w 2))
theorem weightT {u : Reg} {i : Fin n} {r : Bank} {t : List ℚ} (h : Ready n r)
    (hm : e.mem = Orbit.input w j τ z ++ table w t) (hi : Ref r u i) :
    Builds r e w (weight u) (weightTime n w) (WL.weightE z i) := by
  have m : e.mem = table w (Orbit.fields n j τ) ++ (vcode w z ++ table w t) := by
    simp [hm,Orbit.input,vcode,table]
  have c := loadVT (a:=5) (d:=0) h m (by simp [Orbit.fields]) hi
  have g : e.mem = table w (prefixData j τ z ++ t) := by simp [hm,Orbit.input,prefixData,table]
  exact Builds.binT .plus c (Builds.binT .div (Orbit.readT h g (i:=1) rfl) (Orbit.readT h g (i:=2) rfl))
def query (product : Bool) :=
  let f := loadM 5 1 true
  let a := loadM 5 1 false
  if product then bin .mul a f else bin .minus a (bin .mul (bin .mul (weight .i) (weight .j)) f)
def queryTime (n w : ℕ) (product : Bool) :=
  let m := timeM n w 5 1
  let y := weightTime n w
  if product then binTime m m else binTime m (binTime (binTime y y) m)
def formula (product : Bool) (A : MatrixQ n) (z : DistQ n) (F : MatrixQ n) (p : Fin n × Fin n) :=
  if product then Expr.binary .mul (.lit (A p)) (.lit (F p)) else WL.subE A z F p
def result (product : Bool) (A : MatrixQ n) (z : DistQ n) (F : MatrixQ n) :=
  if product then hadQ A F else resid A z F
theorem queryT {r : Bank} {i l : Fin n} (h : Ready n r)
    (hm : e.mem = pair w j τ z A F) (hi : Ref r .i i) (hl : Ref r .j l) (p : Bool) :
    Builds r e w (query p) (queryTime n w p) (formula p A z F (i,l)) := by
  have a := loadMT (s:=prefixData j τ z) (t:=Compact.matrix F) (A:=A) (w:=w)
    (a:=5) (d:=1) (far:=false) h (by rw [hm,array,Compact.matrix_eq];rfl)
    (by simp [prefixData,Orbit.fields,Addr.row,posM];omega) hi hl
  have v := loadMT (s:=prefixData j τ z ++ Compact.matrix A) (t:=[]) (A:=F) (w:=w)
    (a:=5) (d:=1) (far:=true) h (by
      rw [hm,array,pair,← Compact.matrix_eq];simp [prefixData,Orbit.input,table])
    (by simp [prefixData,Orbit.fields,Addr.row,posM,Compact.matrix_len];omega) hi hl
  have u : e.mem = Orbit.input w j τ z ++ table w (Compact.matrix A ++ Compact.matrix F) := by
    rw [hm,pair,← Compact.matrix_eq,← Compact.matrix_eq];simp [table]
  cases p
  · exact Builds.binT .minus a (Builds.binT .mul (Builds.binT .mul (weightT h u hi) (weightT h u hl)) v)
  · exact Builds.binT .mul a v
end GraphRegularity.Gate.Trial
