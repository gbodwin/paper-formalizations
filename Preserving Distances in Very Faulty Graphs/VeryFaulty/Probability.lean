import VeryFaulty.Experiment
namespace VeryFaulty.Source
open Finset

def WHP {Ω : Type} [Fintype Ω] (n c : ℕ) (P : Ω → Prop) : Prop :=
  ∃ B : Finset Ω, B.card*n^c < Fintype.card Ω ∧ ∀ ω, ω ∉ B → P ω

theorem high {Ω : Type} [Fintype Ω] {P : Ω → Prop} {n f b c : ℕ}
    (h : Chance (denom n f c) b P) (hb : b ≤ n*f+1) (hp : 0 < Fintype.card Ω) : WHP n c P := by
  obtain ⟨B,hB,good⟩ := h
  refine ⟨B,?_,good⟩
  by_contra! hn
  have hpos : 0 < B.card := by
    by_contra! hx
    rw [show B.card = 0 by omega,zero_mul] at hn
    omega
  have hh := Nat.mul_le_mul hb hn
  rw [mul_comm B.card _,← mul_assoc] at hh
  unfold denom at hB
  rw [Nat.add_mul,one_mul] at hB
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {R : Rel V} {G H F : Edges V}
    {s t x y : V} {d r f : ℕ} {S : Finset V}

noncomputable def plusLow (R : Rel V) (H : Edges V) (r f : ℕ) :=
  H ∪ univ.biUnion fun x => if (neighbors R x).card < r+2*f then
    (neighbors R x).image (fun y => (x,y)) else ∅

theorem low_spec (valid : Valid true R) (sw : Sourcewise R true S f H)
    (hits : ∀ x (F : Edges V), F.card ≤ f → r ≤ (neighbors (alive R true F) x).card →
      ∃ y ∈ S, y ∈ neighbors (alive R true F) x) :
    Additive R (plusLow R H r f) f 2 ∧ (plusLow R H r f).card ≤ H.card + Fintype.card V*(r+2*f) := by
  classical
  let col := fun x => if (neighbors R x).card < r+2*f then
      (neighbors R x).image (fun y => (x,y)) else ∅
  let B := univ.biUnion col
  have hc : B.card ≤ Fintype.card V*(r+2*f) := by
    rw [← card_univ]
    apply card_biUnion_le_card_mul
    intro x _
    unfold col; split
    · exact card_image_le.trans (by omega)
    · simp
  have hb {x y} (h : (x,y) ∈ B) : R x y := by
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp h
    unfold col at hz
    split at hz
    · obtain ⟨w,hw,he⟩ := mem_image.mp hz
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact neighbor.mp hw
    · contradiction
  have incl {F : Edges V} : ∀ ⦃x y⦄, alive (arcs true H) true F x y →
      alive (arcs true (H ∪ B)) true F x y := by
    rintro x y ⟨h,hh⟩
    exact ⟨h.imp (mem_union_left _) (fun ⟨e,h⟩ => ⟨e,mem_union_left _ h⟩),hh⟩
  refine ⟨⟨?_,?_⟩,(card_union_le _ _).trans (Nat.add_le_add_left hc _)⟩
  · rintro x y (h|⟨_,h⟩)
    · exact (mem_union.mp h).elim (fun h => sw.1 (.inl h)) hb
    · exact valid rfl ((mem_union.mp h).elim (fun h => sw.1 (.inl h)) hb)
  intro F hf s t d p
  induction p with
  | nil => exact ⟨0,by omega,.nil _⟩
  | @step x y t d he p ih =>
    by_cases h : (neighbors R x).card < r+2*f
    · obtain ⟨b,hb,p'⟩ := ih
      have edge : (x,y) ∈ B := by
        apply mem_biUnion.mpr
        refine ⟨x,mem_univ _,?_⟩
        rw [show col x = _ from ite_eq_left h]
        exact mem_image.mpr ⟨y,neighbor.mpr he.1,rfl⟩
      exact ⟨_,by omega,Path.step ⟨.inl (mem_union_right _ edge),he.2⟩ p'⟩
    have hx : ok F x := fun h => he.2 _ h (.inl ⟨rfl,.inl rfl⟩)
    obtain ⟨z,hz,hn⟩ := hits x F hf (survivor_count hx hf (by omega))
    have ez := alive_sym valid (neighbor.mp hn)
    obtain ⟨a,ha,q⟩ := from_source sw hf hz (.step ez (.nil _))
    obtain ⟨b,hb,r⟩ := from_source sw hf hz (.step ez (.step he p))
    exact ⟨a+b,by omega,((q.rev (fun _ _ h => alive_sym arcs_sym h)).join r).mono incl⟩


noncomputable def runPlus (R : Rel V) (f L k : ℕ)
    (z : Draw V (L^(2^f)) k × (tape V L k f).Ω) : Edges V :=
  plusLow R (run R true (capped z.1) f L k z.2) (L^(2^f)) f

theorem trials_ge (n f c : ℕ) : 2*f+1 ≤ trials n f c :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos n.log2)).trans (Nat.le_add_right _ _)

theorem randomized21 (R : Rel V) (sym : Bool) (S : Finset V) (f c : ℕ) (valid : Valid sym R)
    (hS : 0 < S.card) :
    ∃ L, 0 < L ∧ WHP (Fintype.card V) c (fun z =>
      let k := trials (Fintype.card V) f c
      let H := run R sym S f L k z
      Sourcewise R sym S f H ∧ H.card^(2^f) ≤
        S.card * (32*Fintype.card V*k)^(2^f) * Fintype.card V^(2^f-1)) := by
  let n := Fintype.card V
  let k := trials n f c
  let q := 2^f
  have hn : 0 < n := hS.trans_le (card_le_univ _)
  have hq : 0 < q := by unfold q; positivity
  have hk : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) (trials_ge n f c)
  obtain ⟨L,hl,hs,hu⟩ := scale_parameter hS (card_le_univ _) hq
  have hlq : L^q ≤ n := (Nat.le_mul_of_pos_left _ hS).trans hs
  have hs' : S.card*L^q ≤ 8*n*k := hs.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (Nat.le_mul_of_pos_right _ hk))
  have ok := run_scaled R sym S f valid hl hlq hs' (budget_ok c hn) hk (Nat.succ_pos _)
  refine ⟨L,hl,high (ok.mono ?_) (Nat.le_succ _) (tape_pos hn)⟩
  intro z hz
  let H := run R sym S f L k z
  have hc : H.card*L ≤ 16*n^2*k := hz.2
  refine ⟨hz.1,(Nat.mul_le_mul_right_iff hn).mp ?_⟩
  change H.card^q*n ≤ S.card*(32*n*k)^q*n^(q-1)*n
  calc
    _ ≤ H.card^q*(S.card*(2*L)^q) := Nat.mul_le_mul_left _ hu
    _ = S.card*(2*(H.card*L))^q := by rw [show 2*(H.card*L)=H.card*(2*L) by ring,mul_pow]; ring
    _ ≤ S.card*((32*n*k)*n)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((Nat.mul_le_mul_left 2 hc).trans (by apply le_of_eq; ring)) _)
    _ = _ := by rw [mul_pow,Nat.mul_assoc _ (n^(q-1)),← pow_succ,Nat.sub_add_cancel hq]; ring

theorem randomized28 (R : Rel V) (valid : Valid true R) (f c : ℕ)
    (hn : 0 < Fintype.card V) :
    ∃ L, 0 < L ∧ WHP (Fintype.card V) c (fun z =>
      let k := trials (Fintype.card V) f c
      let G := runPlus R f L k z
      Additive R G f 2 ∧ G.card^(2^f+1) ≤
        (36*Fintype.card V*k)^(2^f+1) * Fintype.card V^(2^f)) := by
  let n := Fintype.card V
  let q := 2^f
  let k := trials n f c
  let D := denom n f c
  have hk : 2*f+1 ≤ k := trials_ge _ _ _
  have hd : 0 < D := Nat.succ_pos _
  obtain ⟨L,hl,hL,hu⟩ := scale_parameter (by decide : 0 < 1) hn (Nat.succ_pos q)
  rw [one_mul,pow_succ] at hL
  rw [one_mul] at hu
  let r := L^q
  have hr : 0 < r := Nat.pow_pos hl
  have hrn : r ≤ n := (Nat.le_mul_of_pos_right _ hl).trans hL
  have first := sample_success (fun z => neighbors (alive R true (readFaults z)) z.1)
    hr (budget_ok (f := f) c hn) (lt_of_lt_of_le (Nat.succ_pos _) hk) hn
  have pos : 0 < Fintype.card (Draw V r k × (tape V L k f).Ω) := by
    rw [Fintype.card_prod,Fintype.card_fun]; exact Nat.mul_pos (Nat.pow_pos hn) (tape_pos hn)
  refine ⟨L,hl,high (b := 1+n*f) (Chance.bind hd first _ ?_) (by unfold n; omega) pos⟩
  intro w hit
  let S := capped w
  have hS : S.card ≤ (n/r+1)*k := cap_bound w
  have hits : ∀ x (F : Edges V), F.card ≤ f → r ≤ (neighbors (alive R true F) x).card →
      ∃ y ∈ S, y ∈ neighbors (alive R true F) x := by
    intro x F hc hr'
    obtain ⟨z,rfl,rfl⟩ := encode x F hc
    obtain ⟨y,hy,hr⟩ := hit z hr'
    exact ⟨y,cap_sub w hy,hr⟩
  have hs : S.card*r ≤ 8*n*k := by
    calc
      _ ≤ (n/r+1)*k*r := Nat.mul_le_mul_right _ hS
      _ = (n/r*r+r)*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by have := Nat.div_mul_le_self n r; omega)
  apply (run_scaled R true S f valid hl hrn hs (budget_ok c hn) (lt_of_lt_of_le (Nat.succ_pos _) hk) hd).mono
  intro z hz
  let H := run R true S f L k z
  have hH : H.card*L ≤ 16*n^2*k := hz.2
  let G := plusLow R H r f
  obtain ⟨ag,hG⟩ := low_spec valid hz.1 hits
  change G.card ≤ H.card+n*(r+2*f) at hG
  have hLn : L ≤ n := (Nat.le_mul_of_pos_left _ hr).trans hL
  have low : (r+2*f)*L ≤ k*n := by
    rw [Nat.add_mul]
    calc
      _ ≤ n+2*f*n := Nat.add_le_add hL (Nat.mul_le_mul_left _ hLn)
      _ = (2*f+1)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  have bound : G.card*L ≤ 18*n^2*k := by
    calc
      _ ≤ (H.card+n*(r+2*f))*L := Nat.mul_le_mul_right _ hG
      _ = H.card*L+n*((r+2*f)*L) := by ring
      _ ≤ 16*n^2*k+n*(k*n) := Nat.add_le_add hH (Nat.mul_le_mul_left _ low)
      _ = 17*n^2*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  refine ⟨ag,(Nat.mul_le_mul_right_iff hn).mp ?_⟩
  change G.card^(q+1)*n ≤ (36*n*k)^(q+1)*n^q*n
  calc
    _ ≤ G.card^(q+1)*(2*L)^(q+1) := Nat.mul_le_mul_left _ hu
    _ = (2*(G.card*L))^(q+1) := by rw [← mul_pow]; ring
    _ ≤ (36*n*k*n)^(q+1) := Nat.pow_le_pow_left
      ((Nat.mul_le_mul_left _ bound).trans (by apply le_of_eq; ring)) _
    _ = _ := by rw [mul_pow, Nat.mul_assoc _ (n^q),← pow_succ]

end VeryFaulty.Source
