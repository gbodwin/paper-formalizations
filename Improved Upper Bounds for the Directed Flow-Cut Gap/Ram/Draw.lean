import Ram.Contest
namespace Directed.Ram
open Serial Finset Difference Maker Adaptive Witness
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ} {u : V → ℚ}

def makeDraw (K : ℕ) (u : V → ℚ) (a : V) :=
  let t := scores G K u a
  let f := fetch t.1
  let l := sift (breaks u f)
  let p := Serial.splitAt K 0 l.1
  ((f,p),t.2+l.2+build p)

def drawFee (n : ℕ) := scoreFee n+sortFee (2*n)+panelFee (n^2) (2*n)

theorem draw_spec (hk : 0 < K) (kn : K ≤ Fintype.card V)
    (nn : ∀ i, 0 ≤ u i) (gr : ∀ i, Whole K (u i)) (a : V) :
    let n := Fintype.card V
    let t := makeDraw G K u a
    let f := Program.metric G u a
    t.1 = (f,level K u f) ∧ t.2 ≤ drawFee n := by
  intro n t f
  obtain ⟨e,x,_⟩ := scores_spec G hk nn gr a
  obtain ⟨l,q,b⟩ := break_spec u f
  have bound : K ≤ n^2 := kn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have h := level_spec (G:=G) (i:=a) hk bound nn gr
  unfold f at l q b
  simp only [t,makeDraw,e,l]
  refine ⟨rfl,Nat.add_le_add (Nat.add_le_add x q) ?_⟩
  apply (split_fee _ _ h.1).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _

def mark (U : Finset V) (u f : V → ℚ) (x : ℚ) :=
  skim (fun i => (decide (i ∈ U ∧ f i ≤ x ∧ x < f i + u i),14+(1+4*U.card)+2*(1+5*Fintype.card V)))
    (ids V)
def markFee (n : ℕ) := 1+n*(14+(1+4*n)+2*(1+5*n)+6)

theorem mark_spec (U : Finset V) (u f : V → ℚ) (x : ℚ) :
    (mark U u f x).1.toFinset = hit U u f x ∧ (mark U u f x).2 ≤ markFee (Fintype.card V) := by
  constructor
  · ext i; simp [mark,skim_eq,hit]
  unfold mark
  apply le_trans (skim_fee (p:=14+(1+4*U.card)+2*(1+5*Fintype.card V)) (fun _ _ => le_rfl))
  rw [ids_size]
  have h := card_le_univ U
  unfold markFee
  gcongr

def loopFee (n : ℕ) :=
  46+5*n^2+n*(40+4*(1+5*n)+2*familyRead n+2*(1+4*n))+
    panelFee (n^2) (n^2)+markFee n

theorem loop_bound (P : Finset (Pair V)) (live : P.Nonempty) :
    let n := Fintype.card V
    build (pick P live)+markFee n ≤ loopFee n := by
  intro n
  have z := (request_spec P _ (sorted P).2.1 (sorted P).1 live).2.2
  exact Nat.add_le_add_right (z.trans (Nat.le_add_left ..)) _
end Directed.Ram
