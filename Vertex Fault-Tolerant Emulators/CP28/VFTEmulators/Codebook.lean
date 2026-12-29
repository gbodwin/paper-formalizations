import VFTEmulators.Prune
namespace VFTEmulators.Record
open Live Finset
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k f L r : ℕ}

def slots (k L : ℕ) := 65536*k^2*L
def rate (k r L : ℕ) := 4194304*k^3*r*L
abbrev Packed (V : Type) (f u v : ℕ) :=
  (Fin u → Option (Sym2 V)) × (Fin v → Option (Input.Test V f))

def unpack {u v : ℕ} (p : Packed V f u v) : Length.Code V :=
  (decode p.1,(decode p.2).image (fun z => (z.1,decode z.2)))

def book (V : Type) [DecidableEq V] [Fintype V] (f k L m : ℕ) :=
  univ.image (unpack (V := V) (f := f) (u := m/slots k L) (v := m/(slots k L*f)))

theorem bookSize (m : ℕ) (hf : 0 < f) (hl : Fintype.card V+1 ≤ 2^L) :
    (book V f k L m).card ≤ 2^(m/(2048*k^2)) := by
  let N := Fintype.card V
  have h : Fintype.card (Sym2 V) ≤ N*N := by simpa using Dual.graph_order (univ : Graph V)
  have a : Fintype.card (Option (Sym2 V)) ≤ 2^(L*2) := by
    rw [Fintype.card_option,pow_mul]
    exact le_trans (by nlinarith : Fintype.card (Sym2 V)+1 ≤ (N+1)^2)
      (Nat.pow_le_pow_left hl _)
  have b : Fintype.card (Option (Input.Test V f)) ≤ 2^(L*(2+f)) := by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_option,mul_add,pow_add]
    rw [Fintype.card_option] at a
    have p : 0 < (N+1)^f := by positivity
    rw [pow_mul _ L f]
    exact le_trans (by nlinarith : Fintype.card (Sym2 V)*(N+1)^f+1 ≤
      (Fintype.card (Sym2 V)+1)*(N+1)^f) (Nat.mul_le_mul a (Nat.pow_le_pow_left hl _))
  unfold book
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left a _) (Nat.pow_le_pow_left b _)).trans
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  by_cases h0 : k = 0
  · simp [h0,slots]
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have ha := Nat.div_mul_le_self m (slots k L)
  have hb := Nat.div_mul_le_self m (slots k L*f)
  have hz := Nat.mul_le_mul_right (L*(m/(slots k L*f))*(2048*k^2)) (show 2+f ≤ 3*f by omega)
  unfold slots at *
  nlinarith only [ha,hb,hz]

abbrev Label (S : Graph V) (k : ℕ) := Fin k × ↥S × Bool
def cost {S : Graph V} (f r L : ℕ) (x : Label S k) :=
  rate k r L * (if x.2.2 then f else 1)
def edgeOf {S : Graph V} (x : Label S k) := x.2.1.val

theorem pack {S : Graph V} (U : Finset (Label S k))
    (F : Sym2 V → Finset V) (small : ∀ e ∈ S, (F e).card ≤ f)
    (hk : 0 < k) (hr : 0 < r) (hl : 0 < L) (hf : 0 < f)
    (bound : (∑ i ∈ U, cost f r L i) ≤ (4*r)*(5*Fintype.card (Label S k))) :
    ∃ C ∈ book V f k L S.card, C.1 ⊆ S ∧
      (∀ e W, (e,W) ∈ C.2 → e ∈ S ∧ W = F e) ∧
      ∀ x ∈ U, edgeOf x ∈ C.1 ∧ (x.2.2 → (edgeOf x,F (edgeOf x)) ∈ C.2) := by
  let H := U.filter fun x => x.2.2
  simp only [Label,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_bool] at bound
  have one (x : Label S k) : rate k r L ≤ cost f r L x := by
    unfold cost
    exact Nat.le_mul_of_pos_right _ (by split <;> omega)
  have total : U.card*rate k r L ≤ 4*r*(5*(k*(S.card*2))) := by
    simpa using (sum_le_sum (s := U) (fun i _ => one i)).trans bound
  have marked : H.card*(rate k r L*f) ≤ 4*r*(5*(k*(S.card*2))) := by
    have g : ∀ i ∈ H, rate k r L*f ≤ cost f r L i :=
      fun _ hi => by rw [cost,ite_eq_left (mem_filter.mp hi).2]
    simpa using (sum_le_sum g).trans ((sum_le_sum_of_subset (filter_subset ..)).trans bound)
  have u : U.card ≤ S.card/slots k L := by
    apply (Nat.le_div_iff_mul_le (by unfold slots;positivity)).mpr
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 40*k*r by positivity)
    unfold slots
    unfold rate at total
    nlinarith only [total,show 0 ≤ U.card*k^3*r*L by positivity]
  have v : H.card ≤ S.card/(slots k L*f) := by
    apply (Nat.le_div_iff_mul_le (by unfold slots;positivity)).mpr
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 40*k*r by positivity)
    unfold slots
    unfold rate at marked
    nlinarith only [marked,show 0 ≤ H.card*k^3*r*L*f by positivity]
  have ex (x : Label S k) := encodable _ (small (edgeOf x) x.2.1.property)
  choose w hw using ex
  obtain ⟨a,ea⟩ := encodable (U.image edgeOf) (card_image_le.trans u)
  obtain ⟨b,eb⟩ := encodable (H.image fun x => (edgeOf x,w x)) (card_image_le.trans v)
  refine ⟨unpack (a,b),mem_image_of_mem _ (mem_univ _),?_⟩
  simp only [unpack,ea,eb]
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact x.2.1.property
  · intro e W m
    obtain ⟨z,hz,eq⟩ := mem_image.mp m
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨x.2.1.property,hw x⟩
  intro x hx
  exact ⟨mem_image_of_mem _ hx,fun high => mem_image.mpr
    ⟨(edgeOf x,w x),mem_image_of_mem _ (show x ∈ H from mem_filter.mpr ⟨hx,high⟩),
      Prod.ext rfl (hw x)⟩⟩
end
end VFTEmulators.Record
