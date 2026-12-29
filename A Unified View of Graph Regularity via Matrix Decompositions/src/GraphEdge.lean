import SelectEnd
namespace GraphRegularity.Gate.GraphOut
open Addr Machine Occ.Word Cost
variable {n b w : ℕ} {e : Env} {r : Bank} {d : Data n} {P : Occ.Part (Fin n)}
def edge := bin .div numerator denominator
def edgeTime (n w : ℕ) := binTime (sums n w (cap n w)) (sums n w (wt n w))
theorem edgeT (h : Loop n r) (hg : e.grid = eqGrid P) (hm : e.mem = table w (cells d))
    (p : Fin n × Fin n) (hp : r .p = p.1.val) (hq : r .q = p.2.val) :
    Builds r e w edge (edgeTime n w) (edgeE P d.M d.u p) := by
  have a : Builds r e w numerator (sums n w (cap n w)) (numE P d.M p) := by
    apply doubleT h hm
    intro t i j ht u v m
    have z := maskT ht hg hm u v (p := p) ((m .p (by decide) (by decide)).trans hp)
      ((m .q (by decide) (by decide)).trans hq) le_rfl (matrixT ht hm u v)
    split <;> rename_i hh <;> simpa only [hh,Bool.false_eq_true,↓reduceIte] using z
  have b : Builds r e w denominator (sums n w (wt n w)) (denE P d.u p) := by
    apply doubleT h hm
    intro t i j ht u v m
    exact maskT ht hg hm u v (p := p) ((m .p (by decide) (by decide)).trans hp)
      ((m .q (by decide) (by decide)).trans hq) (by unfold wt binTime; omega) (wtT ht hm u v)
  exact a.binT .div b

inductive Mode where
  | empty | single | active
def cell : Mode → Cmd
  | .empty => zero
  | .single => getM .p .q
  | .active => edge
def weight : Mode → Cmd
  | .active => getV 0 .p
  | _ => Addr.one
def edges (z : Mode) := each .p (each .q (cell z ⋉ .save))
def nodes (z : Mode) := each .p (weight z ⋉ .save)
def code (z : Mode) := edges z ⋉ nodes z
def charge (n w : ℕ) := cap n w+edgeTime n w
def edgesTime (n w : ℕ) := eachTime n (eachTime n (charge n w+saveTime w (residualOps n)+1))
def nodeTime (n w : ℕ) := eachTime n (cap n w+saveTime w (residualOps n)+1)
def duration (n w : ℕ) := edgesTime n w+nodeTime n w+1
def value (z : Mode) (d : Data n) (P : Occ.Part (Fin n)) (p : Fin n × Fin n) :=
  match z with
  | .empty => 0
  | .single => d.M p
  | .active => (Occ.edgeAt d.M d.u P p).1
def node (z : Mode) (d : Data n) : DistQ n :=
  match z with
  | .active => d.u
  | _ => fun _ => 1
def inputGrid (z : Mode) (P : Occ.Part (Fin n)) :=
  match z with
  | .active => eqGrid P
  | _ => []
theorem emitCell (z : Mode) (h : Loop n r) (ha : WL.Sized b d.M)
    (hd : WL.Sized b d.u) (hg : e.grid = inputGrid z P) (hm : e.mem = memory (resWidth n b) d)
    (p : Fin n × Fin n) (hp : r .p = p.1.val) (hq : r .q = p.2.val) :
    let w := resWidth n b
    Runs (cell z ⋉ .save) (charge n w+saveTime w (residualOps n)+1) r e [] r
      (store e (record w (value z d P p))) [] := by
  intro w
  unfold memory at hm
  cases z with
  | empty =>
    exact commit (b:=b) (K:=residualOps n) ((zeroT h.toReady hm).mono (Nat.le_add_right _ _))
      (by change Bits _ ((0:ℚ):ℝ); rw [Rat.cast_zero]; exact Bits.zero) (Nat.zero_le _)
  | single =>
    have t := matrixT h.toReady hm (u:=.p) (v:=.q) (i:=p.1) (j:=p.2)
      ⟨hp,by decide,by decide⟩ ⟨hq,by decide,by decide⟩
    exact commit (b:=b) (K:=residualOps n) (t.mono (Nat.le_add_right _ _)) (ha p) (Nat.zero_le _)
  | active =>
    have t := edgeT (P:=P) h hg hm p hp hq
    have a := edge_valid P ha hd p
    have v := commit (b:=b) (K:=residualOps n) (t.mono (Nat.le_add_left _ (cap n w))) a.1
      (a.2.trans (by unfold residualOps;omega))
    dsimp only at v
    rw [edge_eq] at v
    exact v
end GraphRegularity.Gate.GraphOut
