import Joined
import ReadSpanner

/-!
Composition at the learned-parameter boundary of the two- and three-fault protocols.
The original startup and packet proofs are imported unchanged. External processor v
has dense name e v. Comparisons use the local name-exchange result, the local
membership bit and, for preservers, the census actually returned to the processor.
-/
namespace StartupInterface
open RestorableShortestPaths Binary Distributed Local Discovery Truncated Blocks
open RestorableShortestPaths.Distributed.Additive RestorableShortestPaths.Distributed.Sample
open Preorder DeliveryBudget CheckJoined CheckSpannerBudget IndependentTemporal CheckTemporal

variable {n m m' D w i c σ : Nat} {G G' : Graph (Fin n)} {P P' : Neighbors n}
    {ids ids' : Fin n → Nat} {e e' : Fin n ≃ Fin n} {x : Fin n}
    {edge : Fin m → Arc (Fin n)} {edge' : Fin m' → Arc (Fin n)}
    {S S' : Finset (Fin n)}

def learned (P : Neighbors n) (ids : Fin n → Nat) (i : Nat) (v : Fin n) :=
  localNames P ids (flood P ids (2^i) v) (2^i) v

def census (P : Neighbors n) (ids : Fin n → Nat) (i : Nat) (S : Finset (Fin n)) (v : Fin n) :=
  CheckedStartup.count P ids (flood P ids (2^i) v) (2^i) (fun u => decide (u ∈ S)) v

structure Ready (G : Graph (Fin n)) (P : Neighbors n) (ids : Fin n → Nat)
    (i : Nat) (e : Fin n ≃ Fin n) (edge : Fin m → Arc (Fin n)) : Prop where
  size : 2 ≤ n
  input : Input G P
  valid : Presentation (rename G e) (List.ofFn edge)
  named : ∀ v, learned P ids i v = (n,(e v).val,(P v).map (fun u => (e u).val))

def Counted (P : Neighbors n) (ids : Fin n → Nat) (i : Nat) (S : Finset (Fin n)) : Prop :=
  0 < S.card ∧ ∀ v, census P ids i S v = S.card

theorem preserver (hp : Input G P) (hc : Connected G) (hd : Diameter G D) (hn : 2 ≤ n)
    (hi : Function.Injective ids) (hw : ∀ x, ids x < 2^w) (hw' : 0 < w)
    (S : Finset (Fin n)) (hs : 0 < S.card) (c : Nat) :
    ∃ i o, Elected G P ids D w i o ∧ Counted P ids i S ∧
      ∃ e : Fin n ≃ Fin n, ∃ m, ∃ edge : Fin m → Arc (Fin n),
        Ready G P ids i e edge ∧
        (∀ v, census P ids i S v = (S.map e.toEmbedding).card) ∧
        clause₂ G P S c D i e edge ∧ clause₃ G P S c D i e edge := by
  obtain ⟨i,o,he,hcount,e,hsize,hnames,m,edge,h,h₂,h₃⟩ :=
    CheckJoined.check hp hc hd hn hi hw hw' S hs c
  exact ⟨i,o,he,⟨hs,hcount⟩,e,m,edge,⟨hn,hp,h,hnames⟩,
    fun v => (hcount v).trans hsize.symm,h₂,h₃⟩

theorem spanner (hp : Input G P) (hc : Connected G) (hd : Diameter G D) (hn : 2 ≤ n)
    (hi : Function.Injective ids) (hw : ∀ x, ids x < 2^w) (hw' : 0 < w) (c : Nat) :
    ∃ i o, Elected G P ids D w i o ∧ ∃ e : Fin n ≃ Fin n, ∃ m,
      ∃ edge : Fin m → Arc (Fin n), Ready G P ids i e edge ∧
        let T := neighborImage P e
        let d := 2*2^i
        Spanned₂ (rename G e) T edge d c (PortExecution.outputs₂ T edge (c+2)) ∧
        Spanned₃ (rename G e) T edge d c (PortExecution.outputs₃ T edge (c+2)) ∧
        (∀ (z : Coin n 2 × Random₂ n m c) x y,
          let C := centers z.1
          let xs := signals T C 2 x ++ all₂ T edge d C z.2 x y
          Runtime n 2 D (speed₂ n c) (expense i + postElection (2^i) + xs.length) ∧
          ∀ v, some v ∈ xs → v.length ≤ allowance n (c+2)) ∧
        (∀ (z : Coin n 8 × Random₃ n m c) x y,
          let C := centers z.1
          let xs := signals T C 3 x ++ all₃ T edge d C z.2 x y
          Runtime n 8 D (speed₃ n c) (expense i + postElection (2^i) + xs.length) ∧
          ∀ v, some v ∈ xs → v.length ≤ allowance n (c+2))
    := by
  obtain ⟨i,o,he,_⟩ := normalize hp hc hd hn hi hw hw'
  obtain ⟨e,hnames⟩ := Preorder.names hp hi he.reached
  obtain ⟨m,edge,h⟩ := indexed (rename G e)
  exact ⟨i,o,he,e,m,edge,⟨hn,hp,h,fun v => by unfold learned; rw [he.chosen,hnames]⟩,
    CheckSpannerBudget.both hn hc hd he e edge h hp c⟩

theorem ports (a : Ready G P ids i e edge) (b : Ready G' P' ids' i e' edge')
    (same : learned P ids i (e.symm x) = learned P' ids' i (e'.symm x)) :
    neighborImage P e x = neighborImage P' e' x := by
  apply (List.map_injective_iff.mpr (Fin.val_injective (n := n)))
  rw [a.named,b.named] at same
  simpa only [neighborImage,List.map_map,Function.comp_def] using
    congrArg (fun t : Nat × Nat × List Nat => t.2.2) same

theorem sourceCount (ha : Counted P ids i S) (v : Fin n) (e : Fin n ≃ Fin n)
    (hz : census P ids i S v = σ) :
    (S.map e.toEmbedding).card = σ ∧ 0 < σ ∧ σ ≤ n := by
  have h := (ha.2 v).symm.trans hz
  exact ⟨(Finset.card_map _).trans h,h ▸ ha.1,by
    rw [← h]; simpa only [Fintype.card_fin] using S.card_le_univ⟩

theorem physical₂ {z : Tape₂ n m c σ} {z' : Tape₂ n m' c σ}
    (a : Ready G P ids i e edge) (b : Ready G' P' ids' i e' edge')
    (same : learned P ids i (e.symm x) = learned P' ids' i (e'.symm x))
    (ha : Counted P ids i S) (hb : Counted P' ids' i S')
    (hz : census P ids i S (e.symm x) = σ) (hz' : census P' ids' i S' (e'.symm x) = σ)
    (bit : e.symm x ∈ S ↔ e'.symm x ∈ S')
    (ht : ∀ y ∈ neighborImage P e x, x < y → distribute (ordered edge) z.1 x y = distribute (ordered edge') z'.1 x y)
    (hr : z.2.1 x = z'.2.1 x)
    (hw : privateWord z.2.2 x = privateWord z'.2.2 x) :
    (S.map e.toEmbedding).card = σ ∧ (S'.map e'.toEmbedding).card = σ ∧
    let j := pipeline n σ (2*2^i) 2
    Checks (neighborImage P e) (neighborImage P' e') x (PortExecution.outputs₂ (neighborImage P e) edge c j (S.map e.toEmbedding) z)
      (PortExecution.outputs₂ (neighborImage P' e') edge' c j (S'.map e'.toEmbedding) z')
      (all₂ (neighborImage P e) edge (2*2^i) (S.map e.toEmbedding) z) (all₂ (neighborImage P' e') edge' (2*2^i) (S'.map e'.toEmbedding) z') c (total₂ n σ (2*2^i) c) := by
  obtain ⟨_,hs,hsn⟩ := sourceCount ha _ e hz
  have bits : x ∈ S.map e.toEmbedding ↔ x ∈ S'.map e'.toEmbedding := by
    simpa only [Finset.mem_map_equiv] using bit
  refine ⟨(sourceCount ha _ e hz).1,(sourceCount hb _ e' hz').1,?_⟩
  exact IndependentTemporal.physical₂ a.size hs hsn a.valid b.valid
    (input_rename a.input e) (input_rename b.input e') (ports a b same)
    ht bits hr hw (2*2^i)

theorem physical₃ {z : Tape₃ n m c σ} {z' : Tape₃ n m' c σ}
    (a : Ready G P ids i e edge) (b : Ready G' P' ids' i e' edge')
    (same : learned P ids i (e.symm x) = learned P' ids' i (e'.symm x))
    (ha : Counted P ids i S) (hb : Counted P' ids' i S')
    (hz : census P ids i S (e.symm x) = σ) (hz' : census P' ids' i S' (e'.symm x) = σ)
    (bit : e.symm x ∈ S ↔ e'.symm x ∈ S')
    (ht : ∀ y ∈ neighborImage P e x, x < y → distribute (ordered edge) z.1 x y = distribute (ordered edge') z'.1 x y)
    (hr : z.2.1 x = z'.2.1 x)
    (hq : z.2.2.1 x = z'.2.2.1 x)
    (hw : privateWord z.2.2.2 x = privateWord z'.2.2.2 x) :
    (S.map e.toEmbedding).card = σ ∧ (S'.map e'.toEmbedding).card = σ ∧
    let j := pipeline n σ (2*2^i) 8
    Checks (neighborImage P e) (neighborImage P' e') x (PortExecution.outputs₃ (neighborImage P e) edge c j (S.map e.toEmbedding) z)
      (PortExecution.outputs₃ (neighborImage P' e') edge' c j (S'.map e'.toEmbedding) z')
      (all₃ (neighborImage P e) edge (2*2^i) (S.map e.toEmbedding) z) (all₃ (neighborImage P' e') edge' (2*2^i) (S'.map e'.toEmbedding) z') c (total₃ n σ (2*2^i) c) := by
  obtain ⟨_,hs,hsn⟩ := sourceCount ha _ e hz
  have bits : x ∈ S.map e.toEmbedding ↔ x ∈ S'.map e'.toEmbedding := by
    simpa only [Finset.mem_map_equiv] using bit
  refine ⟨(sourceCount ha _ e hz).1,(sourceCount hb _ e' hz').1,?_⟩
  exact IndependentTemporal.physical₃ a.size hs hsn a.valid b.valid
    (input_rename a.input e) (input_rename b.input e') (ports a b same)
    ht bits hr hq hw (2*2^i)

theorem additive₂ {z : Coin n 2 × Random₂ n m c} {z' : Coin n 2 × Random₂ n m' c}
    (a : Ready G P ids i e edge) (b : Ready G' P' ids' i e' edge')
    (same : learned P ids i (e.symm x) = learned P' ids' i (e'.symm x))
    (ht : ∀ y ∈ neighborImage P e x, x < y → distribute (ordered edge) z.2.1 x y = distribute (ordered edge') z'.2.1 x y)
    (hc : z.1 x = z'.1 x) (hr : z.2.2.1 x = z'.2.2.1 x)
    (hw : privateWord z.2.2.2 x = privateWord z'.2.2.2 x) :
    let U := centers z.1
    let V := centers z'.1
    let j := pipeline n (quota n 2 c) (2*2^i) 2
    Spans (neighborImage P e) (neighborImage P' e') x U V 2 (PortExecution.outputs₂ (neighborImage P e) edge (c+2) j U z.2)
      (PortExecution.outputs₂ (neighborImage P' e') edge' (c+2) j V z'.2)
      (fun u v => signals (neighborImage P e) U 2 u ++ all₂ (neighborImage P e) edge (2*2^i) U z.2 u v)
      (fun u v => signals (neighborImage P' e') V 2 u ++ all₂ (neighborImage P' e') edge' (2*2^i) V z'.2 u v)
      c (total₂ n (quota n 2 c) (2*2^i) (c+2)) := by
  exact IndependentTemporal.additive₂ a.size a.valid b.valid
    (input_rename a.input e) (input_rename b.input e') (ports a b same)
    ht hc hr hw (2*2^i)

theorem additive₃ {z : Coin n 8 × Random₃ n m c} {z' : Coin n 8 × Random₃ n m' c}
    (a : Ready G P ids i e edge) (b : Ready G' P' ids' i e' edge')
    (same : learned P ids i (e.symm x) = learned P' ids' i (e'.symm x))
    (ht : ∀ y ∈ neighborImage P e x, x < y → distribute (ordered edge) z.2.1 x y = distribute (ordered edge') z'.2.1 x y)
    (hc : z.1 x = z'.1 x) (hr : z.2.2.1 x = z'.2.2.1 x)
    (hq : z.2.2.2.1 x = z'.2.2.2.1 x)
    (hw : privateWord z.2.2.2.2 x = privateWord z'.2.2.2.2 x) :
    let U := centers z.1
    let V := centers z'.1
    let j := pipeline n (quota n 8 c) (2*2^i) 8
    Spans (neighborImage P e) (neighborImage P' e') x U V 3 (PortExecution.outputs₃ (neighborImage P e) edge (c+2) j U z.2)
      (PortExecution.outputs₃ (neighborImage P' e') edge' (c+2) j V z'.2)
      (fun u v => signals (neighborImage P e) U 3 u ++ all₃ (neighborImage P e) edge (2*2^i) U z.2 u v)
      (fun u v => signals (neighborImage P' e') V 3 u ++ all₃ (neighborImage P' e') edge' (2*2^i) V z'.2 u v)
      c (total₃ n (quota n 8 c) (2*2^i) (c+2)) := by
  exact IndependentTemporal.additive₃ a.size a.valid b.valid
    (input_rename a.input e) (input_rename b.input e') (ports a b same)
    ht hc hr hq hw (2*2^i)

#print axioms StartupInterface.preserver
#print axioms StartupInterface.spanner
#print axioms StartupInterface.ports
#print axioms StartupInterface.sourceCount
#print axioms StartupInterface.physical₂
#print axioms StartupInterface.physical₃
#print axioms StartupInterface.additive₂
#print axioms StartupInterface.additive₃
end StartupInterface
