import ShortcutComm.LiftHops
import ShortcutComm.Compose
import ShortcutComm.Algorithm
import ShortcutComm.Reduce

/-! Composition of Algorithm 1 and the reductions in Appendix B.2. -/
namespace ShortcutComm.Dags
open Protocol Chance Connectors Sampling Bypass
noncomputable section

abbrev Context (V : Type) := State V × Graph V
abbrev Coins (V : Type) := Algorithm.Coins V × Finset V
abbrev PublicData (V : Type) := Context V × List (List V)

variable {V : Type} [Fintype V] [DecidableEq V] {A B : Graph V} {D : ℕ}

/-- PathBFS on the deleted paths is deterministic and independent of
both samples, so we communicate its results with the public prefix. -/
def prepare (V : Type) [Fintype V] [DecidableEq V] (D : ℕ) :
    Protocol (Graph V) (Graph V) (Context V) :=
  (reduce V D).bind fun s => (gather s.paths).map (Prod.mk s)

theorem prepare_spec (hg : DAG (A ⊔ B)) (hd : 1 ≤ D) (hn : D ≤ Fintype.card V) :
    let c := (prepare V D).out A B
    let K := ceilDiv (Fintype.card V) D
    Invariant (A ⊔ B) K c.1 ∧ Short (residual c.1 (A ⊔ B)) K ∧ c.1.paths.length ≤ D ∧
    Data (A ⊔ B) c.1.paths c.2 ∧
    (prepare V D).cost A B ≤ 68 * D * Fintype.card V * Nat.clog 2 (Fintype.card V + 1) := by
  obtain ⟨hi,hf,hl,hc⟩ := reduce_spec hg hd hn
  obtain ⟨hk,_,_⟩ := ceil_bounds hd hn
  simp only [prepare,out_bind,out_map,cost_bind,cost_map]
  refine ⟨hi,finished_short hf hk,hl,gather_spec
    (fun p hp => edges_of_ordered (hi.paths p hp).1),?_⟩
  refine le_trans (Nat.add_le_add
    (le_trans hc (Nat.mul_le_mul_right _ (show D+1 ≤ 2*D by omega)))
    (le_trans (gather_bits _ _ _) (Nat.mul_le_mul_right _ hl))) ?_
  exact le_of_eq (by ring)

def augment (c : Context V) (ω : Coins V) (E : Edges V) :=
  E ∪ Lift.extra c.1.paths c.2 ω.2

def extraDraw (V : Type) [Fintype V] [DecidableEq V] (D h : ℕ) :=
  (Algorithm.algorithm V D h).fresh (samples Finset.univ D h)
    (samples_nonempty _ _ _) (fun (_ : Finset V) e => e)

def dag (V : Type) [Fintype V] [DecidableEq V] (D h : ℕ) :
    Public (Graph V) (Graph V) (PublicData V) (Coins V) (Edges V) :=
  (extraDraw V D h).after (prepare V D)
    (fun c => residual c.1) (fun c => residual c.1) augment

theorem dag_eval (A B : Graph V) (D h : ℕ) :
    let c := (prepare V D).out A B
    let p := dag V D h
    let q := Algorithm.algorithm V D h
    let a := residual c.1 A
    let b := residual c.1 B
    p.coins A B = q.coins a b ×ˢ samples Finset.univ D h ∧
    (∀ ω, (p.run ω).out A B = augment c ω ((q.run ω.1).out a b)) ∧
    (∀ ω, (p.run ω).cost A B = (prepare V D).cost A B + (q.run ω.1).cost a b) := by
  simp [dag,extraDraw,Public.after,Public.fresh,Public.coins,Public.run_out,
    Public.run_cost,Nat.add_assoc]

def edgeFactor (n h : ℕ) := Algorithm.edgeFactor n h + (Nat.clog 2 (n+1) + 1 + 2 * (32*h+1))
def bitFactor (n h : ℕ) := 68 * Nat.clog 2 (n+1) + Algorithm.bitFactor n h

theorem bits {n h c m : ℕ} (hn : D^3 ≤ n) (hc : c ≤ 68 * D * n * Nat.clog 2 (n+1))
    (hm : m * D^2 ≤ Algorithm.bitFactor n h * n^2) :
    (c+m) * D^2 ≤ bitFactor n h * n^2 := by
  rw [Nat.add_mul,bitFactor,Nat.add_mul]
  refine Nat.add_le_add (le_trans (Nat.mul_le_mul_right _ hc) ?_) hm
  calc
    _ = 68 * Nat.clog 2 (n+1) * n * D^3 := by ring
    _ ≤ 68 * Nat.clog 2 (n+1) * n * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring

theorem size {n h c m : ℕ} (hn : D^3 ≤ n)
    (hc : c * D^3 ≤ Algorithm.edgeFactor n h * n^2)
    (hm : m ≤ (Nat.clog 2 (n+1) + 1 + 2 * (32*h+1)) * n) :
    (c+m) * D^3 ≤ edgeFactor n h * n^2 := by
  rw [Nat.add_mul,edgeFactor,Nat.add_mul]
  refine Nat.add_le_add hc (le_trans (Nat.mul_le_mul hm hn) ?_)
  exact le_of_eq (by rw [Nat.mul_assoc, sq])

theorem dag_spec (hg : DAG (A ⊔ B)) (hd : 8 ≤ D) (hn : D^3 ≤ Fintype.card V) (h : ℕ) :
    let p := dag V D h
    (∀ ω ∈ p.coins A B,
      rel ((p.run ω).out A B) ≤ Ahead (A ⊔ B) ∧
      ((p.run ω).out A B).card * D^3 ≤ edgeFactor (Fintype.card V) h * (Fintype.card V)^2 ∧
      (p.run ω).cost A B * D^2 ≤ bitFactor (Fintype.card V) h * (Fintype.card V)^2) ∧
    Bound (p.coins A B) (fun ω => Valid (A ⊔ B) (rel ((p.run ω).out A B)) D)
      (Fintype.card V * Fintype.card V * 4) (2^h) := by
  have hn' : D ≤ Fintype.card V := le_trans (Nat.le_self_pow (by decide) D) hn
  obtain ⟨hi,hs,hl,ht,hc⟩ := prepare_spec hg (by omega : 1 ≤ D) hn'
  obtain ⟨_,_,hk⟩ := ceil_bounds (by omega : 1 ≤ D) hn'
  let c := (prepare V D).out A B
  let a := residual c.1 A
  let b := residual c.1 B
  have he : a ⊔ b = residual c.1 (A ⊔ B) := residual_sup _ _ _
  have hd' : DAG (a ⊔ b) := he.symm ▸ hi.dag hg
  have hs' : Short (a ⊔ b) (ceilDiv (Fintype.card V) D) := he.symm ▸ hs
  obtain ⟨hw,hv⟩ := Algorithm.bounded_dag hd hn hd' hs' hk h
  obtain ⟨ec,eo,eb⟩ := dag_eval A B D h
  simp only [ec,eo,eb,augment,rel_union]
  constructor
  · intro ω hω
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hω
    obtain ⟨ha,hm,hb⟩ := hw _ h1
    rw [he] at ha
    refine ⟨sup_le (fun x y e => ⟨(ha x y e).1,hi.reach _ _ (ha x y e).2⟩)
      (Lift.sound hg hi ht),?_,bits hn hc hb⟩
    exact le_trans (Nat.mul_le_mul_right _ (Finset.card_union_le _ _))
      (size hn hm (Lift.size_extra hg hi hl (by omega) hn' h2 _))
  · have eq : Fintype.card V * Fintype.card V * 4 =
        Fintype.card V * Fintype.card V * 2 + Fintype.card V * Fintype.card V * 2 := by omega
    rw [eq]
    apply hv.mix
    intro ω _ hp
    rw [he] at hp
    exact Lift.valid hg hi ht hd hp h

end
end ShortcutComm.Dags
