import LocalError.FourWork
namespace LocalError.DP
open SimpleGraph Finset Network Ordered Bernoulli Bits
variable {n : ℕ}

structure Outcome (n : ℕ) where
  decoded : Bool
  words : ℕ
  bits : ℕ
  result : Report (Fin n)

def binary (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → ℚ)
    (r j q : ℕ) (f : Supply (stackSize n (r^2) j) q) : Outcome n :=
  let z := Bits.read (stackCode n (r^2) j) q f
  let b := width (stackSize n (r^2) j) * z.2
  match z.1 with
  | none => ⟨false,z.2,b,⟨∅,0,0⟩⟩
  | some g => ⟨true,z.2,b,execute G (List.finRange n) w r g⟩

def bounded (r j q : ℕ) (o : Outcome n) : Prop :=
  o.words ≤ q ∧ o.bits = width (stackSize n (r^2) j) * o.words ∧
  o.result.samples ≤ j*(blocks*limit n (r^2)) ∧
  o.result.slots ≤ j*(blocks*scanLimit n (n/r^4))

theorem binary_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℚ) (r j q : ℕ) (f : Supply (stackSize n (r^2) j) q) :
    let o := binary G w r j q f
    o.result.edges = fromBits (mapAt G (List.finRange n) w r) f ∧
    (o.decoded = false ↔ f ∈ exhausted (stackCode n (r^2) j) q) ∧
    o.bits = bitReads (stackCode n (r^2) j) f ∧ bounded r j q o := by
  have hv : (List.finRange n).toFinset = univ := by ext; simp
  have hr := read_le (stackCode n (r^2) j) f
  rw [exhausted_mem]
  unfold binary fromBits
  dsimp only
  cases h : (Bits.read (stackCode n (r^2) j) q f).1 with
  | none => exact ⟨rfl,by simp,rfl,hr,rfl,Nat.zero_le _,Nat.zero_le _⟩
  | some g =>
    obtain ⟨he,_,hs,hc⟩ := execute_spec G (List.nodup_finRange n) hv w r g
    conv at hs => rhs; rw [Fintype.card_fin]
    conv at hc => rhs; rw [Fintype.card_fin]
    exact ⟨he,by simp,rfl,hr,rfl,hs,hc⟩

theorem binary_guarantee {N : Network (Fin n)} [DecidableRel N.G.Adj]
    {w : Sym2 (Fin n) → ℚ} (hw : ∀ e, (w e : ℝ) = N.w e)
    (P : Finset (Fin n × Fin n)) (r j q : ℕ) (hr : 0 < r) (hl : r^2 ≤ 3*n) (he : n ≤ r^5) :
    let m := stackSize n (r^2) j
    ∃ D : Finset (Supply m q),
      (2^q*128^j)*D.card ≤ (128^j+2^q*P.card)*Fintype.card (Supply m q) ∧
      ∀ f : Supply m q,
        let o := binary N.G w r j q f
        bounded r j q o ∧ N.Valid o.result.edges ∧
        o.result.edges.card ≤ j*(244800*(n*r^2)) ∧
        (f ∉ D → N.Spans P o.result.edges 4) := by
  intro m
  have hd : 0 < r^2 := Nat.pow_pos hr
  have hn : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin];omega
  let e := stackCode n (r^2) j
  have hm : 0 < m := by
    have h := stacksExist (Fin n) j hd hn
    rw [Fintype.card_congr e,Fintype.card_fin] at h
    exact h
  have hv : (List.finRange n).toFinset = univ := by ext; simp
  obtain ⟨E,hf,hb,hg⟩ := stack_spec (List.nodup_finRange n) hv hw P r j hr
    (by simpa using hl) (by simpa using he)
  obtain ⟨D,hD,hout⟩ := failing e hm q _ _ E hf
  refine ⟨D,hD,?_⟩
  intro f o
  have hh := binary_spec N.G w r j q f
  refine ⟨hh.2.2.2,?_⟩
  unfold o
  rw [hh.1]
  unfold fromBits
  cases h : (Bits.read (stackCode n (r^2) j) q f).1 with
  | none =>
    refine ⟨by simp [Valid],Nat.zero_le _,?_⟩
    intro hn'
    obtain ⟨g,hg',_⟩ := hout f hn'
    unfold e at hg'
    rw [h] at hg'
    contradiction
  | some g =>
    have hc := (hb g).2
    conv at hc => rhs; rw [← mul_assoc blocks,Fintype.card_fin]
    refine ⟨(hb g).1,hc,?_⟩
    intro hh'
    obtain ⟨a,ha,hgood⟩ := hout f hh'
    unfold e at ha
    obtain rfl := Option.some.inj (ha.symm.trans h)
    exact hg a hgood

end LocalError.DP
