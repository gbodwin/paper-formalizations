import Directed.Fill
namespace Directed.Program
open Finset Witness
variable {V K : Type} [LinearOrder V] [Fintype V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : V → V → Prop} [DecidableRel G] {w d : V → K} {a b : V} {B ε : K}
    {U : Finset V} {h : ℕ}


def replace (G : V → V → Prop) [DecidableRel G] (U : Finset V) (w d : V → K)
    (a b : V) (B ε : K) : V → K :=
  let D := fill G U w d a b B ε U.card ∅
  fun x => if x ∈ U then if x ∈ D then 4*w x else 0 else 1

theorem replace_spec (he : 0 < ε) (hb : 0 ≤ B) (hsm : B + ε ≤ 1/4)
    (hh : (3:K)*h*(B+ε) ≤ 1/2) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x ∈ U, w x ≤ B)
    (hd : Label G w d a b) (hf : Far G w a b) :
    let w' := replace G U w d a b B ε
    ∃ P : Finset (Tile V h), Packed (Rel G U) d ε P ∧
      Far G w' a b ∧ (∀ x, 0 ≤ w' x) ∧ (∀ x ∈ U, w' x ≤ 4*B) ∧
      (∑ x ∈ U, w' x) * ε ≤ 8*B*P.card := by
  obtain ⟨P,hp,hs,heq⟩ := fill_spec he hb hsm hh hw hc hd hf U.card ∅
    (by simp [Packed]) (by simp [used])
  simp only [used,biUnion_empty] at heq
  have e : replace G U w d a b B ε = refresh U w P := by
    unfold replace refresh
    rw [← heq]
    rfl
  rw [e]
  let u := refresh U w P
  have h0 (x) : 0 ≤ u x := by
    have := hw x
    unfold u refresh
    split_ifs <;> positivity
  refine ⟨P,hp,?_,h0,?_,?_⟩
  · intro S hcan
    by_cases he : S ⊆ U
    · have eq : ∑ x ∈ S, u x = 4 * ∑ x ∈ S ∩ used P, w x := by
        rw [← sum_ite_mem,mul_sum]
        exact sum_congr rfl (fun x hx => by simp [u,refresh,he hx,mul_ite])
      rw [eq]
      linarith [hs S he hcan]
    obtain ⟨x,hx,hn⟩ := not_subset.mp he
    have eq : u x = 1 := by simp [u,refresh,hn]
    exact eq.ge.trans (single_le_sum (fun i _ => h0 i) hx)
  · intro x hx
    have := hc x hx
    simp only [refresh,hx,↓reduceIte]
    split <;> linarith
  · have bound : (used P).card * ε ≤ (P.card:K)*2 := by
      have hsum : (↑(∑ q ∈ P, q.used.card):K) * ε ≤ (P.card:K)*2 := by
        rw [Nat.cast_sum,sum_mul]
        exact (sum_le_sum fun q hq => (hp.1 q hq).size).trans_eq (by simp [nsmul_eq_mul])
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) he.le).trans hsum
    have hm : ∑ x ∈ U, u x ≤ (used P).card * (4*B) := by
      calc
        _ ≤ ∑ x ∈ U, if x ∈ used P then 4*B else 0 := by
          apply sum_le_sum
          intro x hx
          have := hc x hx
          simp only [u,refresh,hx,↓reduceIte]
          split <;> linarith
        _ ≤ _ := by
          rw [sum_ite_mem U (used P) (fun _ => 4*B),sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by positivity)
    exact (mul_le_mul_of_nonneg_right hm he.le).trans (by
      linarith only [mul_le_mul_of_nonneg_right bound hb])

variable {J : Type} [Fintype J] {M : K} {r D : ℕ}
def next (G : V → V → Prop) [DecidableRel G] (pair : J → V × V) (U : Finset V)
    (w d : J → V → K) (B ε : K) (i : J) :=
  replace G U (w i) (d i) (pair i).1 (pair i).2 B ε
theorem next_spec {pair : J → V × V} {w d : J → V → K} (valid : Valid G pair U w B) (hd : ∀ i, Label G (w i) (d i) (pair i).1 (pair i).2)
    (hs : ∀ x y, Rel G U x y → value d x y ≤ M) (hm : 0 ≤ M)
    (he : 0 < ε) (hb : 0 ≤ B) (hsm : B + ε ≤ 1/4)
    (hh : (3:K)*h*(B+ε) ≤ 1/2) (hh0 : 0 < h) (hD : h ≤ 2^D)
    (hr : 0 < r) (hrh : r ≤ h)
    (bal : (Fintype.card V:K) * (r:K)^2 ≤ 4 * (h:K)^3) :
    let w' := next G pair U w d B ε; Valid G pair U w' (4*B) ∧
      mass U w' * (h*r*ε^2) ≤ 96*B*Fintype.card V*(D+1:K)*M := by
  classical
  let u := next G pair U w d B ε
  choose P hpu using fun j => replace_spec he hb hsm hh (valid.nn j) (valid.cap j) (hd j) (valid.far j)
  have hg := fun j => (hpu j).1
  have hsc := distinct_cost hg hs
  have hc := congestion (R := Rel G U) (fun hx hy => compose hx hy)
    (fun i : Σ j, ↥(P j) => (hg i.1).1 _ i.2.property) he hm hsc hh0 hD hr hrh bal
  refine ⟨⟨fun j => (hpu j).2.2.1,fun j => (hpu j).2.2.2.1,fun j => (hpu j).2.1⟩,?_⟩
  have h1 : mass U u * ε ≤ 8*B*(Fintype.card (Σ j, ↥(P j)):K) := by
    rw [mass,sum_mul,Fintype.card_sigma,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun j _ => by simpa only [Fintype.card_coe,u,next] using (hpu j).2.2.2.2
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (h:K)*r*ε by positivity)
  have h3 := mul_le_mul_of_nonneg_left hc (show 0 ≤ (8:K)*B by positivity)
  linarith only [h2,h3]

end Directed.Program
