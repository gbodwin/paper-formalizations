import LocalError.TapeGraph
namespace LocalError.Bernoulli
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {t k : ℕ} {vs : List V}

theorem passes (hd : vs.Nodup) (hv : vs.toFinset = univ) (f : Tape V t k) :
    (sampleTape vs k f).label.isSome = true ↔ f ∈ passed V t k := by
  obtain ⟨he,_,hs⟩ := sample_spec vs hd hv k f
  rw [passed,event_mem,Option.isSome_iff_exists]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,(hs x hx).1,he.symm.trans hx⟩,
    fun ⟨x,_,hx⟩ => ⟨x,he.trans hx⟩⟩

abbrev PairTape (V : Type) [Fintype V] (d : ℕ) :=
  Tape V (Fintype.card V) (6*d) × Tape V (d*1) 6

def completed (vs : List V) {d : ℕ} (f : PairTape V d) :=
  (sampleTape vs (6*d) f.1).label.isSome && (sampleTape vs 6 f.2).label.isSome

def bill (vs : List V) {d : ℕ} (f : PairTape V d) :=
  operations (sampleTape vs (6*d) f.1) + operations (sampleTape vs 6 f.2)

def limit (n d : ℕ) :=
  6 + (3*n+1)*(horizon n n (6*d) + horizon n (d*1) 6)

theorem pairPaid (hd : vs.Nodup) (hv : vs.toFinset = univ) {d : ℕ} (f : PairTape V d) :
    bill vs f ≤ limit (Fintype.card V) d := by
  apply (Nat.add_le_add (paid hd hv f.1) (paid hd hv f.2)).trans
  exact le_of_eq (by unfold limit; ring)

end LocalError.Bernoulli
namespace LocalError.Network
open Finset Bernoulli
variable {V Ω : Type} [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
  {N : Network V} {P : Finset (V × V)} {S : Finset Ω} {H : Ω → Finset (Sym2 V)}
  {c : ℝ} {m : ℕ}

theorem ConstantTrial.exhaustion (j : ℕ) (h2 : 128*323^j ≤ 324^j) (T : N.ConstantTrial P c m S H)
    (done : Ω → Bool) (hd : ∀ x, done x = true ↔ x ∈ S) (h : Fintype.card Ω ≤ 4*S.card) :
    let K := fun x => if done x then H x else ∅
    N.Trial P c (j*m) univ (fun f : Fin j → Ω => univ.biUnion (fun i => K (f i))) := by
  intro K
  have hu : (univ : Finset Ω).Nonempty := T.live.mono (subset_univ _)
  have hk (x : Ω) : N.Valid (K x) ∧ (K x).card ≤ m := by
    unfold K
    split
    · exact T.bound x ((hd x).mp ‹_›)
    · simp [Valid]
  let _ := Fintype.card_pos_iff.mp (card_pos.mpr hu |>.trans_eq card_univ)
  refine ⟨univ_nonempty,?_,?_⟩
  · intro f _
    refine ⟨validUnion _ (fun i => (hk (f i)).1),?_⟩
    simpa using card_biUnion_le_card_mul univ (fun i => K (f i)) m (fun i _ => (hk _).2)
  intro z hz
  obtain ⟨X,hx,hc,ht⟩ := T.success z hz
  let Y := Fintype.piFinset (δ := fun _ : Fin j => Ω) (fun _ => univ \ X)
  refine ⟨Y,subset_univ _,?_,?_⟩
  · have h1 : 324*(univ \ X).card ≤ 323*Fintype.card Ω := by
      have he := card_sdiff_add_card_eq_card (subset_univ X)
      rw [card_univ] at he
      omega
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,
      show Y.card = (univ \ X).card^j by simp [Y,Fintype.card_piFinset]]
    apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ) < 324^j by positivity)
    calc
      _ = 128*(324*(univ \ X).card)^j := by rw [mul_pow,mul_left_comm]
      _ ≤ 128*(323*Fintype.card Ω)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = 128*323^j*Fintype.card Ω^j := by rw [mul_pow,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  · intro f _ hno
    have hsome : ∃ i, f i ∈ X := by
      by_contra! hbad
      exact hno (Fintype.mem_piFinset.mpr (fun i => mem_sdiff.mpr ⟨mem_univ _,hbad i⟩))
    obtain ⟨i,hi⟩ := hsome
    have hg : N.Good (K (f i)) z c := by
      simpa [K,(hd _).mpr (hx hi)] using ht _ hi
    exact hg.mono (inUnion (fun i => K (f i)) (mem_univ i))
end LocalError.Network
