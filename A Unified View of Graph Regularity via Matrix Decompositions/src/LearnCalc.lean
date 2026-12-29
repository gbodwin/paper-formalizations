import LearnPrograms
namespace GraphRegularity.Gate.LearnRun.Calc
open Machine Addr Orbit Cost
variable {n w j b : ℕ} {P : ℚ} {e : Env}
variable {x p a : DistQ n} {v : VecQ n}
inductive State where
  | run (s : S)
  | clear (n : ℕ) (m y : Store)
  | round (n : ℕ) (s : Round.State)
  | done (n : ℕ) (y : Store)
def step : State → Option State
  | .run s =>
    match Addr.step s with
    | some t => some (.run t)
    | none => match s with
      | .go [] r ⟨m,[],y⟩ [] => some (.clear (r .size) m y)
      | _ => none
  | .clear n (_::m) y => some (.clear n m y)
  | .clear n [] y => some (.round n (.next y []))
  | .round n s =>
    match Round.step s with
    | some t => some (.round n t)
    | none => match s with
      | .done y => some (.done n y)
      | _ => none
  | _ => none
def start (c : Cmd) (n : ℕ) (m : Store) :=
  State.run (.go [each .i (c ⋉ .save)] (fresh n) ⟨m,[],[]⟩ [])
def price (n w k l : ℕ) := eachTime n (k+saveTime w (adjOps n)+1)+(l+1+(Round.time n w+1)+1)
theorem clearT (n : ℕ) (m y : Store) :
    Within step (m.length+1) (.clear n m y) (.round n (.next y [])) := by
  induction m with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
theorem run {c : Cmd} {k : ℕ} {m : Store} (f : Fin n → Expr)
    (small : ∀ i, WL.Valid b (adjOps n) (f i))
    (h : ∀ (i : Fin n) (t : Store), Builds (put (fresh n) .i i.val) ⟨m,[],t⟩
      (precision n b) c k (f i)) :
    let w := precision n b
    Within step (price n w k m.length) (start c n m)
      (.done n (vcode w fun i => Round.clipped (f i).value)) := by
  intro w
  let y : DistQ n := fun i => (f i).value
  have a := batch (r:=fresh n) (n:=n) (e:=⟨m,[],[]⟩) .i rfl (by decide) rfl
    (fun i => record w (y i)) (a:=c ⋉ .save) (k:=k+saveTime w (adjOps n)+1)
    (fun i t => commit (h i (t++[])) (small i).1 (small i).2)
  rw [← vcode_eq] at a
  have v := (a []).lift (g:=step) State.run (by intro i j l;simp only [step,l])
  have g := clearT n m (vcode w y)
  have t : ∀ i, Fits w (rep (y i)) := fun i =>
    fits_bits ((Expr.valBits (small i).1).mono (by unfold Expr.width;gcongr;exact (small i).2))
  have z := (Round.execute y t).lift (g:=step) (.round n) (by intro i j l;simp only [step,l])
  simp only [store,List.append_nil] at v
  exact v.trans (.cons rfl (g.trans (z.trans (.one rfl))))

def payCost (n w : ℕ) := price n w (payTime n w) (5*(w+1)+2*n*(w+1))
def stepCost (n w : ℕ) := price n w (updateTime n w) (5*(w+1)+n*(w+1)+(n*(w+1)+n*(w+1)))
theorem award (hn : n ≤ b) (hj : j ≤ b) (hv : WL.Sized b v) (P : ℚ) :
    let w := precision n b
    Within step (payCost n w) (start pay n (header w n j P ++ vector w v))
      (.done n (vcode w (payout j v))) := by
  intro w
  have a := run (m:=mem w j P (axes v)) (c:=pay) (k:=payTime n w) (reward j v)
    (pay_ok hn hj hv) (fun i _ => payT (j:=j) (P:=P) (v:=v)
      ((loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)) rfl rfl
      ⟨rfl,by decide,by decide⟩)
  have u : mem w j P (axes v) = header w n j P ++ vector w v := by
    simp [mem_eq,axes,vector]
  rw [u,List.length_append,lenH,lengthV] at a
  simp only [pay_eq] at a
  exact a
theorem advance {k t : ℕ} (hx : WL.Scores k x) (hk : k ≤ b) (hp : WL.Sized b p)
    (hz : ∀ i, 0 ≤ p i) (ha : WL.Scores t a) (ht : t ≤ b) (j : ℕ) (P : ℚ) :
    let w := precision n b
    Within step (stepCost n w)
      (start update n (Orbit.input w j P x ++ (vcode w p ++ vcode w a)))
      (.done n (vcode w (stepQ x p a))) := by
  intro w
  have u := run (m:=mem w j P [x,p,a]) (c:=update) (k:=updateTime n w) (raw x p a)
    (raw_ok (hx.bits hk) hp (ha.bits ht)) (fun i _ => updateT (j:=j) (P:=P) (x:=x) (p:=p) (a:=a)
      ((loopReady n).toReady.set .i i.val (by decide) (by decide) (by decide)) rfl rfl
      ⟨rfl,by decide,by decide⟩)
  have l : mem w j P [x,p,a] = Orbit.input w j P x ++ (vcode w p ++ vcode w a) := by
    simp [mem_eq,input_eq,List.append_assoc]
  rw [l] at u
  simp only [raw_eq hx hz ha,input_eq,List.length_append,lenH,lenX] at u
  rw [input_eq]
  exact u
end GraphRegularity.Gate.LearnRun.Calc
