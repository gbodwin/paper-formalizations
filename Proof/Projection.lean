import Records
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}

theorem key_count (K : Finset (Key N)) : K.card ≤ N*N := by
  have hs : K ⊆ (catalog N).toFinset := by
    intro k _
    obtain ⟨x,y⟩ := k
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map.mpr
      ⟨(x,y),List.mem_product.mpr ⟨by simp,by simp⟩,rfl⟩))
  exact (card_le_card hs).trans ((List.toFinset_card_le _).trans (all_spec N).2.2)

def pull (p : Ports n m N) (A : Ids m) (es : List (Fin N × Fin N)) :=
  A.filter fun e => es.any (fun a => decide (s(a.1,a.2) = p.key e)) = true

theorem pull_spec (p : Ports n m N) (A : Ids m) (es : List (Fin N × Fin N)) :
    pull p A es = p.down A (StoredSample.edgeSet es) := by
  ext e
  simp [pull,Ports.down,StoredSample.edgeSet]

def costDown (m len : ℕ) := (m+1)*(8+4*len)
theorem down_bound {z len : ℕ} (hm : m+1 ≤ z) (hl : len+1 ≤ z) :
    costDown m len ≤ 12*z^2 := by
  rw [show 12*z^2 = z*(12*z) by ring]
  unfold costDown
  gcongr;omega

def project (p : Ports n m N) (A : Ids m) (xs : List (Row N)) (q : ℕ) :=
  let u := (Ports.actual N).seed xs q
  let v := (Ports.actual N).pack xs u.1.1 q
  ((p.down A u.1.1,fun i : Fin (q+1) => pull p A (v.1 i),u.2+v.2),
   costDown m u.1.1.card + ∑ i, costDown m (v.1 i).length)

theorem project_spec (p : Ports n m N) (A : Ids m) (xs : List (Row N)) (q : ℕ)
    (hv : Valid xs) (hd : q+2 < N) (hl : xs.length ≤ N*N) {z : ℕ}
    (hm : m+1 ≤ z) (hq : q+2 ≤ z) (hN : N*N+1 ≤ z) :
    (project p A xs q).1 = p.prepare A xs q ∧ (project p A xs q).2 ≤ 64*z^3 := by
  obtain ⟨_,_,hc,_⟩ := assembled_polynomial SeedMatrix.Meter.polynomial_seed
  obtain ⟨_,_,hlen,_⟩ := hc N xs hv q hd
  let K := ((Ports.actual N).seed xs q).1.1
  let es := ((Ports.actual N).pack xs K q).1
  have hs : costDown m K.card ≤ 12*z^2 := down_bound hm (by have := key_count K;omega)
  have ht : ∀ i, costDown m (es i).length ≤ 12*z^2 := by
    intro i
    have h : (es i).length ≤ xs.length := hlen i
    exact down_bound hm (by omega)
  have hh : ∑ i, costDown m (es i).length ≤ (q+1)*(12*z^2) := by
    simpa using sum_le_sum (s:=univ) (fun i _ => ht i)
  constructor
  · simp only [project,Ports.prepare,pull_spec]
    rfl
  · apply le_trans (add_le_add hs hh)
    rw [show 12*z^2+(q+1)*(12*z^2) = (q+2)*(12*z^2) by ring]
    exact (Nat.mul_le_mul_right _ hq).trans (by rw [show z*(12*z^2) = 12*z^3 by ring];omega)

end LightEFTSpanners.NativeWeighted.Layers.Tariff
