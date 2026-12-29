import VFTEmulators.DigitCost
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k f d : ℕ}
local notation "N" => Fintype.card V

theorem expectation (X : Input V) (f b : ℕ) (hk : k ≤ N) (pk : 0 < k) (hd : 0 < d) :
    (∑ z : Random V k d, fullCost X f (highQuery b z)) ≤
      Fintype.card (Random V k d)*(worst N f k + surcharge N k d) := by
  let A := surcharge N k d
  let M := 2^depth N k
  let extra := fun a : Seed V k (alphabet N k d) =>
    if a ∈ delay V k d then A*M^3 else 0
  have count : (∑ z : Random V k d, extra (encode V k d z)) ≤ Fintype.card (Random V k d)*A := by
    rw [Equiv.sum_comp (encode V k d) extra,Fintype.card_congr (encode V k d)]
    unfold extra
    rw [← sum_filter,sum_const,smul_eq_mul]
    have h : (univ.filter fun x => x ∈ delay V k d) = delay V k d := by ext;simp
    rw [h]
    have less : M^3*(delay V k d).card ≤ Fintype.card (Seed V k (alphabet N k d)) :=
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < (N+1)^7))).trans
        (delay_rate hk hd)
    exact le_trans (le_of_eq (by ring : (delay V k d).card * (A*M^3) =
      M^3*(delay V k d).card*A)) (Nat.mul_le_mul_right A less)
  have h := sum_le_sum (s := univ) (fun z _ => (high_charge X f b pk hd z).2)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at h
  rw [mul_add]
  exact h.trans (Nat.add_le_add_left count _)

abbrev Fair (V : Type) [Fintype V] (k : ℕ) :=
  Group V k → Fin (bits (Fintype.card V) k) → Fin 2

def pack (V : Type) [Fintype V] (k : ℕ) :
    Fair V k ≃ Seed V k (cells (Fintype.card V) k) :=
  Equiv.piCongrRight fun _ => finFunctionFinEquiv

theorem pull {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (S : Finset J) (a c : ℕ) (h : a*S.card ≤ c*Fintype.card J) :
    a*(S.image e.symm).card ≤ c*Fintype.card I := by
  rw [card_image_of_injective _ e.symm.injective,Fintype.card_congr e];exact h

theorem short_cost (X : Input V) (f d b : ℕ) (pk : 0 < k) (z : Seed V k (cells N k)) :
    let A := shortQuery d b z
    (charge X f A).1.2 = scan X f (quick b (binary N d k) z) ∧
    fullCost X f A ≤ worst N f k := by
  intro A
  have fee : ∀ g h, (A g h).2 ≤ prefixTicks N k + 0 := by
    intro g h
    simp [A,shortQuery]
  obtain ⟨eq,c⟩ := charge_ok X f A 0 fee
  have a : answers A = quick b (binary N d k) z := rfl
  rw [a] at eq
  exact ⟨eq,Nat.add_le_add (header_le X f pk) c⟩

theorem transport {I J G : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (a c : ℕ) (P R : G → Prop) (A : I → G) (B : J → G)
    (eq : ∀ z, A z = B (e z)) (safeAll : ∀ z, P (B z))
    (bound : ∃ E : Finset J, a * E.card ≤ c * Fintype.card J ∧ ∀ z ∉ E, R (B z)) :
    (∀ z, P (A z)) ∧ ∃ E : Finset I, a * E.card ≤ c * Fintype.card I ∧
      ∀ z ∉ E, R (A z) := by
  obtain ⟨E,small,ok⟩ := bound
  refine ⟨fun z => by rw [eq];exact safeAll _,E.image e.symm,pull e E a c small,?_⟩
  intro z good
  rw [eq]
  exact ok _ (fun m => good (mem_image.mpr ⟨_,m,Equiv.symm_apply_apply ..⟩))

theorem bounded_time (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N) :
    let D := speed N f k
    let Ω := Fair V k
    let program := fun z : Ω => shortQuery D (32*k*D) (pack V k z)
    let out := fun z : Ω => (charge X f (program z)).1.2
    (∀ z : Ω, fullCost X f (program z) ≤ worst N f k ∧
      Emulator X.G (out z) (undirected X.W) f (2*k-1)) ∧
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ 2*Fintype.card Ω ∧
      ∀ z ∉ E, GoodSize N f k D (out z).card := by
  intro D Ω program out
  obtain ⟨safeAll,small⟩ := binary_guarantee X hf pk hk
  have bound (z : Ω) := short_cost X f D (32*k*D) pk (pack V k z)
  have all := transport (pack V k) ((N+1)^7) 2
    (fun G => Emulator X.G G (undirected X.W) f (2*k-1))
    (fun G => GoodSize N f k D G.card) out
    (fun u => scan X f (quick (32*k*D) (binary N D k) u))
    (fun z => (bound z).1) safeAll small
  exact ⟨fun z => ⟨(bound z).2,all.1 z⟩,all.2⟩

theorem exact_time (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N) :
    let D := speed N f k
    let Ω := Random V k D
    let program := fun z : Ω => highQuery (32*k*D) z
    let out := fun z : Ω => (charge X f (program z)).1.2
    (∑ z : Ω, fullCost X f (program z)) ≤ Fintype.card Ω * expected N f k ∧
    (∀ z : Ω, Emulator X.G (out z) (undirected X.W) f (2*k-1)) ∧
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      ∀ z ∉ E, GoodSize N f k D (out z).card := by
  intro D Ω program out
  have hd : 0 < D := speed_pos N hf pk
  have le : D ≤ upper N f k := scale_limit _ _ pk
  obtain ⟨safeAll,E,small,ok⟩ := exact_guarantee X hf pk hk
  have eq (z : Ω) : out z = scan X f
      (quick (32*k*D) (exactRule N D k) (encode V k D z)) := by
    rw [← lazy_eq hd]
    exact (high_charge X f _ pk hd z).1
  refine ⟨(expectation X f _ hk pk hd).trans ?_,fun z => ?_,
    E.image (encode V k D).symm,?_,?_⟩
  · unfold expected surcharge unitTicks wideTicks
    gcongr
  · rw [eq];exact safeAll _
  · rw [card_image_of_injective _ (encode V k D).symm.injective,Fintype.card_congr (encode V k D)]
    exact small
  intro z good
  rw [eq]
  exact ok (encode V k D z) (fun m => good (mem_image.mpr ⟨_,m,Equiv.symm_apply_apply ..⟩))
end
end VFTEmulators.Stream
