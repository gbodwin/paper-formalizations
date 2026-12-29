import Generate.Keys

namespace PolynomialVFT.Generate

/-- Independent counter for a row of the generated array. One outer key visit,
measured arithmetic, one scan of first labels, one scan of second labels at
the matching first label, one record per emission, plus a row header. -/
def visits (g : Plan) (x : ℕ) :=
  1 + ((List.range g.keys).map (fun i => (g.eval i x).2 + 1 + 2*g.q)).sum
    + (row g x).length

def preparation (g : Plan) (n : ℕ) :=
  g.setup + ((List.range n).map (visits g)).sum

theorem bounded_sum {n b : ℕ} {h : ℕ → ℕ} (a : ∀ i < n, h i ≤ b) :
    ((List.range n).map h).sum ≤ n*b := by
  apply le_trans (List.sum_le_length_nsmul _ b ?_)
  · simp
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact a _ (List.mem_range.mp hi)

theorem row_cost {g : Plan} {W f x : ℕ} (hf : 1 ≤ f) (hw : 1 ≤ W)
    (hk : 1 ≤ g.keys) (a : Ready g f W) (ok : ∀ i < g.keys, (g.eval i x).1 < g.q) :
    visits g x ≤ 80*W*g.keys*f := by
  have he : ((List.range g.keys).map (fun i => (g.eval i x).2 + 1 + 2*g.q)).sum ≤
      g.keys*(40*W+1+2*g.q) := bounded_sum fun i _ =>
    Nat.add_le_add_right (Nat.add_le_add_right (a.2.2 i x) _) _
  have hW : 1 ≤ W*f := Nat.mul_pos hw hf
  unfold visits
  nlinarith only [he,row_size ok,hk,Nat.mul_le_mul_left g.keys a.1,
    Nat.mul_le_mul_left g.keys hW,Nat.mul_le_mul_left (g.keys*W) hf]

variable {V I : Type} [Fintype V] {q : ℕ} [NeZero q]
variable {rank : V ≃ Fin (Fintype.card V)} {g : Plan} {h : I → V → ZMod q}
variable {e : I ≃ Fin g.keys}

theorem prep_bound {f W B : ℕ} (hf : 1 ≤ f) (hw : 1 ≤ W) (hn : f ≤ Fintype.card V)
    (hk : 1 ≤ g.keys) (hb : g.keys ≤ B) (a : Ready g f W) (u : Matches g rank h e) :
    preparation g (Fintype.card V) ≤ 1104*W*B*f*Fintype.card V := by
  have hs : ((List.range (Fintype.card V)).map (visits g)).sum ≤
      Fintype.card V * (80*W*g.keys*f) := by
    apply bounded_sum
    intro x hx
    obtain ⟨v,hv⟩ := rank.surjective ⟨x,hx⟩
    have := valid u v
    rw [hv] at this
    exact row_cost hf hw hk a this
  have hc := a.2.1.trans (Nat.le_mul_of_pos_right _ (hf.trans hn))
  unfold preparation
  apply (Nat.add_le_add hc hs).trans
  nlinarith only [Nat.mul_le_mul_left (1104*W*f*Fintype.card V) hb]

theorem address_bound {x z : ℕ} (ok : ∀ i < g.keys, (g.eval i x).1 < g.q)
    (hz : z ∈ row g x) : z < g.q*(g.q*g.keys) := by
  obtain ⟨i,hi,hs⟩ := List.mem_flatMap.mp hz
  have hh := List.mem_range.mp hi
  obtain ⟨b,hb,c,hc,_,_,rfl⟩ := (mem_chunk (ok _ hh)).mp hs
  simpa only [addr,zero_add] using increase (d:=0) (increase (d:=0) hh hb) hc

end PolynomialVFT.Generate
