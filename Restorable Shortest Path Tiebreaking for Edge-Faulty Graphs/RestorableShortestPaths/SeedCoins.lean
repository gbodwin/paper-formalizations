import RestorableShortestPaths.PrimeCoins
import RestorableShortestPaths.PrivateCongestion

/-! # Sampling each field coefficient from one private binary word -/

namespace RestorableShortestPaths.Schedule.Private

variable {C k N w : Nat} [Fact N.Prime]
abbrev SeedBits (C k w : Nat) := (Fin C × Fin k) → Fin w → Bool

def seedTape (z : SeedBits C k w) : Tape C k N :=
  fun u j => ZMod.finEquiv N (Coins.reduce (fun ij => Randomized.sampleIndex (z ij)) (u,j))

/-- Changing words stored at other center/coordinate pairs never changes
this coefficient. -/
theorem seed_owned {z z' : SeedBits C k w} (u : Fin C) (j : Fin k) (he : z (u,j) = z' (u,j)) :
    seedTape (N := N) z u j = seedTape z' u j := by simp [seedTape,Coins.reduce,he]

noncomputable def asField : ((Fin C × Fin k) → Fin N) ≃ Tape C k N where
  toFun := fun a u j => ZMod.finEquiv N (a (u,j))
  invFun := fun a ij => (ZMod.finEquiv N).symm (a ij.1 ij.2)
  left_inv := by intro a;funext ij;simp
  right_inv := by intro a;funext u j;simp

theorem fair_transfer (B : Finset (Tape C k N)) (scale : Nat)
    (hB : B.card*scale ≤ Fintype.card (Tape C k N)) (hw : N*(C*k) ≤ 2^w) :
    (Finset.univ.filter (fun z : SeedBits C k w => seedTape z ∈ B)).card*scale ≤
      4*Fintype.card (SeedBits C k w) := by
  classical
  let E := asField (N := N) (C := C) (k := k)
  let B' := B.map E.symm.toEmbedding
  have he : B'.card*scale ≤ N^(C*k) := by
    simpa only [B',Finset.card_map,Fintype.card_fun,ZMod.card,Fintype.card_fin,
      ← Nat.pow_mul,Nat.mul_comm k C] using hB
  let T := 2^w
  have ht := Coins.transfer (T := T) B' scale (by simpa using he) (pow_pos (by decide) _) (by simpa using hw)
  let BitE : SeedBits C k w ≃ ((Fin C × Fin k) → Fin T) :=
    Equiv.piCongrRight fun _ => Equiv.ofBijective _ (Randomized.sample_bijective w)
  let F (z : SeedBits C k w) := seedTape (N := N) z ∈ B
  let G (z : (Fin C × Fin k) → Fin T) := Coins.reduce (p := N) z ∈ B'
  have hg (z : SeedBits C k w) : F z ↔ G (BitE z) := by
    unfold F G B'
    rw [Finset.mem_map]
    constructor
    · exact fun h => ⟨seedTape z,h,by funext ij; simp [E,asField,seedTape,BitE,Coins.reduce]⟩
    · rintro ⟨x,hx,he⟩
      have he' : E (Coins.reduce (BitE z)) = x := by rw [← he];exact E.apply_symm_apply x
      exact (show seedTape z=x from he') ▸ hx
  have hh := Fintype.card_congr (Equiv.subtypeEquiv (p := F) (q := G) BitE hg)
  simp only [Fintype.card_subtype] at hh
  have hc : Fintype.card (SeedBits C k w) = T^Fintype.card (Fin C × Fin k) := by
    rw [Fintype.card_congr BitE];simp
  rw [hc]
  apply le_trans _ ht
  exact Nat.mul_le_mul_right _ (le_of_eq hh)

end RestorableShortestPaths.Schedule.Private
