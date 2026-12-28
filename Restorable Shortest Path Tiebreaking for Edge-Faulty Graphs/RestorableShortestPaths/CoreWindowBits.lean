import RestorableShortestPaths.CoreWindowCodec

/-!
# A common bound for every physical word

For n ≥ 2 a single slot allows (48+2c) floor(log₂ n) bits. This covers
the private edge exchange, the base pipeline, both orders of ancestor
records with delays, and all serialized search and record packets.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Binary

variable {n m bits q c a : Nat}

theorem code_small (hn : 2 ≤ n) (ha : 0 < a) (hm : m ≤ n^a) (i : Fin m) :
    (vertexCode i).length ≤ (2*a)*n.log2 := by
  have h₁ : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  have h₂ := (Nat.pow_lt_pow_iff_left ha.ne').mpr (Nat.lt_log2_self (n := n))
  have h₃ : m.log2 < (n.log2+1)*a := by
    rw [Nat.log2_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)),Nat.pow_mul]
    exact hm.trans_lt h₂
  rw [vertex_width]
  exact (Nat.succ_le_of_lt h₃).trans (by nlinarith)

theorem ids₁_bound (hn : 2 ≤ n) : addresses₁ n ≤ n^5 := by
  have h : addresses₁ n = n^3 := by unfold addresses₁;ring
  rw [h]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem ids₂_bound (n : Nat) : addresses₂ n ≤ n^5 := by
  unfold addresses₂
  exact le_of_eq (by ring)

theorem ids_bound (_hn : 2 ≤ n) : n ≤ n^5 := Nat.le_self_pow (by decide) n

theorem short_tag (hn : 2 ≤ n) (hm : m ≤ n^5) (i : Fin m) (b : Bits) :
    (tag i b).length ≤ 10*n.log2+b.length := by
  rw [tag,List.length_append]
  exact Nat.add_le_add_right (code_small hn (by decide) hm i) _

theorem short_arc (hn : 2 ≤ n) (e : Arc (Fin n)) :
    (arcWord e).length ≤ 4*n.log2 :=
  code_small hn (show 0 < 2 by decide) (by rw [Nat.pow_two]) _

theorem short_delay (hn : 2 ≤ n) (hq : q ≤ 20*n*n) (i : Fin q) :
    (vertexCode i).length ≤ 14*n.log2 := by
  apply code_small hn (show 0 < 7 by decide)
  have hh : 20 ≤ n^5 := by
    exact Nat.le_trans (by decide : 20 ≤ 2^5) (Nat.pow_le_pow_left hn 5)
  exact hq.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)).trans (le_of_eq (by ring)))

def allowance (n c : Nat) := (48+2*c)*n.log2

structure WireLimit (n c bits q : Nat) : Prop where
  data : ∀ {m}, m ≤ n^5 → ∀ (i : Fin m) (p : Packet n bits),
    (tag i (wire p)).length ≤ allowance n c
  arc : ∀ {m}, m ≤ n^5 → ∀ (i : Fin m) (e : Arc (Fin n)),
    (tag i (arcWord e)).length ≤ allowance n c
  offer : ∀ (s : Fin n) (v : Fin q), (tag s (vertexCode v)).length ≤ allowance n c
  mark : ∀ (s : Fin n) (u : Mark n q), (markWord s u).length ≤ allowance n c
  frame : ∀ {m}, m ≤ n^5 → ∀ (i : Fin m) (s : Fin n) (r : Record n),
    ∀ b ∈ encodeRecord bits i s r, b.length ≤ allowance n c

theorem wire_limit (hn : 2 ≤ n) (hq : q ≤ 20*n*n) (c : Nat) :
    WireLimit n c (Local.distanceSize n (c+5)) q := by
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  have hh : 48*n.log2 ≤ allowance n c := Nat.mul_le_mul_right _ (by omega)
  have hdata {m : Nat} (hm : m ≤ n^5) (i : Fin m) (p : Packet n (Local.distanceSize n (c+5))) :
      (tag i (wire p)).length ≤ allowance n c := by
    apply (short_tag hn hm i _).trans
    apply (Nat.add_le_add_left (wire_short hn (Local.small hn (c+5)) p) _).trans
    unfold allowance
    nlinarith
  refine ⟨hdata,?_,?_,?_,?_⟩
  · intro m hm i e
    exact (short_tag hn hm i _).trans ((Nat.add_le_add_left (short_arc hn e) _).trans
      (by omega))
  · intro s v
    exact (short_tag hn (ids_bound hn) s _).trans
      ((Nat.add_le_add_left (short_delay hn hq v) _).trans (by omega))
  · intro s u
    have h₁ : (vertexCode s).length ≤ 2*n.log2 := by rw [vertex_width];omega
    have h₂ : (vertexCode (finProdFinEquiv u.edge)).length ≤ 4*n.log2 := short_arc hn _
    have h₃ := short_delay hn hq u.forward
    have h₄ := short_delay hn hq u.backward
    simp only [markWord,tag,List.length_append]
    omega
  · intro m hm i s r b hb
    simp only [encodeRecord,List.mem_cons,List.mem_map] at hb
    rcases hb with rfl | rfl | ⟨e,_,rfl⟩
    · exact hdata hm i _
    · have h₂ : n+1 ≤ n^2 := by nlinarith
      exact (code_small hn (by decide) h₂ _).trans (by omega)
    · exact (short_arc hn e).trans (by omega)

end RestorableShortestPaths.Distributed.Truncated
