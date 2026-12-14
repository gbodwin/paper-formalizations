import OnlineReachabilityPreservers.RaffleCleaning

/-! Read each seed modulo a path-dependent divisor. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M : ℕ} {I Ω T : Type*} [LinearOrder I] [Fintype I]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List (Fin n)}
  {j : T → I} {x y : T → Fin n}

variable {Q : ℕ}

def residue (hq : ∀ i, 0 < q i) (i : I) (z : Fin Q) : Fin (q i) :=
  ⟨z.val % q i,Nat.mod_lt _ (hq i)⟩

theorem uniform {m r : ℕ} (hr : 0 < r) (b : Fin r) :
    (univ.filter fun z : Fin (m*r) => (⟨z.val % r,Nat.mod_lt _ hr⟩ : Fin r) = b).card = m := by
  let e : Fin m × Fin r ≃ Fin (m*r) := finProdFinEquiv
  have h : (univ.filter fun z : Fin (m*r) => (⟨z.val % r,Nat.mod_lt _ hr⟩ : Fin r) = b)
      = univ.image (fun i : Fin m => e (i,b)) := by
    ext z
    change z ∈ univ.filter (fun t => (e.symm t).2 = b) ↔ _
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro eq
      exact ⟨(e.symm z).1,by rw [← eq];exact e.apply_symm_apply _⟩
    rintro ⟨i,rfl⟩
    rw [e.symm_apply_apply]
  rw [h,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (e.injective h)).1),
    card_univ,Fintype.card_fin]

omit [LinearOrder I] [Fintype I] in
theorem balanced (hq : ∀ i, 0 < q i) (div : ∀ i, q i ∣ Q) :
    Balanced (residue (Q := Q) hq) (fun i => Q/q i) := by
  intro i b
  unfold residue
  have aux (m r : ℕ) (hr : 0 < r) (d : r ∣ m) (v : Fin r) :
      (univ.filter fun z : Fin m => (⟨z.val % r,Nat.mod_lt _ hr⟩ : Fin r) = v).card = m/r := by
    obtain ⟨a,e⟩ := d
    rw [mul_comm] at e
    subst m
    rw [uniform hr,Nat.mul_div_cancel _ hr]
  exact aux _ _ (hq i) (div i) b

omit [LinearOrder I] in
theorem compatible (hq : ∀ i, 0 < q i)
    (good : ∀ ⦃i l⦄, Contact rows j x y k i l → q i ∣ q l) :
    Compatible rows j x y k (residue (Q := Q) hq) := by
  intro i l contact z w same
  have eq : z.val % q l = w.val % q l := congrArg Fin.val same
  have d := good contact
  apply Fin.ext
  change z.val % q i = w.val % q i
  rw [← Nat.mod_mod_of_dvd z.val d,eq,Nat.mod_mod_of_dvd _ d]

end OnlineReachabilityPreservers.Raffle
