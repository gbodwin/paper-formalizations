import LocalError.WideBinary
namespace LocalError.Raised
open Finset Bernoulli Network SimpleGraph DP Ordered Bits
variable {n : ℕ}
def wide_run (L : Table n) (j q : ℕ) (f : Input n j q) : Option (Outcome n) :=
  if clean L then some (wide_binary (graph L) (weight L) (fifth n) j q f) else none

theorem wide_run_spec (L : Table n) (hc : clean L = true) (hn : 0 < n)
    (P : Finset (Fin n × Fin n)) (j q : ℕ) :
    ∃ D : Finset (Input n j q),
      (2^q*128^j)*D.card ≤ (128^j+2^q*P.card)*Fintype.card (Input n j q) ∧
      ∀ f : Input n j q, ∃ o, Raised.wide_run L j q f = some o ∧ bounded (fifth n) j q o ∧
        (model L hc).Valid o.result.edges ∧
        o.result.edges.card ≤ j*(961600*(n*(fifth n)^2)) ∧
        o.result.edges.card^5 ≤ (3846400*j)^5*n^7 ∧
        (f ∉ D → (model L hc).Spans P o.result.edges 4) := by
  let _ : DecidableRel (model L hc).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  obtain ⟨hr,hl,he,hu⟩ := fifth_spec hn
  obtain ⟨D,hd,h⟩ := wide_binary_guarantee (N := model L hc) (w := weight L)
    (fun _ => rfl) P _ j q hr hl he
  refine ⟨D,hd,?_⟩
  intro f
  obtain ⟨hb,hv,hs,hg⟩ := h f
  rw [Raised.wide_run,ite_eq_left hc]
  refine ⟨_,rfl,hb,hv,hs,(Nat.pow_le_pow_left hs 5).trans ?_,hg⟩
  calc
    _ = (961600*j*n)^5*((fifth n)^5)^2 := by ring
    _ ≤ (961600*j*n)^5*(2^5*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
    _ = _ := by ring

def wide_packed (L : Table n) (j q : ℕ) (f : Packed n j q) : Option (Outcome n) :=
  if clean L then
    let r := fifth n
    let z := decode (stackCode n (r^2) j) q f
    let b := width (stackSize n (r^2) j) * z.2
    match z.1 with
    | none => some ⟨false,z.2,b,⟨∅,0,0⟩⟩
    | some g => some ⟨true,z.2,b,wide_execute (graph L) (List.finRange n) (weight L) r g⟩
  else none

theorem wide_packed_eq (L : Table n) (j q : ℕ) (f : Packed n j q) :
    wide_packed L j q f = Raised.wide_run L j q (expand _ q f) := by
  unfold wide_packed Raised.wide_run wide_binary
  split
  · dsimp only
    rw [decode_eq]
    cases (Bits.read _ _ _).1 <;> rfl
  · rfl

theorem wide_packed_spec (L : Table n) (hc : clean L = true) (hn : 0 < n)
    (P : Finset (Fin n × Fin n)) (j q : ℕ) :
    ∃ D : Finset (Packed n j q),
      (2^q*128^j)*D.card ≤ (128^j+2^q*P.card)*Fintype.card (Packed n j q) ∧
      ∀ f : Packed n j q, ∃ o, wide_packed L j q f = some o ∧ bounded (fifth n) j q o ∧
        (model L hc).Valid o.result.edges ∧
        o.result.edges.card ≤ j*(961600*(n*(fifth n)^2)) ∧
        o.result.edges.card^5 ≤ (3846400*j)^5*n^7 ∧
        (f ∉ D → (model L hc).Spans P o.result.edges 4) := by
  obtain ⟨E,he,h⟩ := Raised.wide_run_spec L hc hn P j q
  let e := expand (stackSize n ((fifth n)^2) j) q
  refine ⟨E.map e.symm.toEmbedding,?_,?_⟩
  · rw [card_map,Fintype.card_congr e]
    exact he
  intro f
  obtain ⟨o,ho,hb,hv,hs,hp,hg⟩ := h (e f)
  rw [wide_packed_eq]
  refine ⟨o,ho,hb,hv,hs,hp,fun hf => hg (fun hm => hf ?_)⟩
  exact mem_map.mpr ⟨e f,hm,e.symm_apply_apply f⟩
end LocalError.Raised
