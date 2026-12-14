import OnlineReachabilityPreservers.CoveCover

/-! Group short returns by the binary order of their block distance.
The number of returns in each band is unrestricted. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cove
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M k b h r : ℕ} {rows src sel : Family n p}
variable {i : Fin p} {x y z : Fin n} {a : List (Fin p)}

def Band (src : Family n p) (W : ℕ) (i : Fin p) (x y : Fin n) (t : Fin (n+1)) :=
  block src W i x + 2^t.val ≤ block src W i y ∧
    block src W i y < block src W i x + 2*2^t.val

theorem Return.band (ret : Return src W k i x y a) (ss : ∀ i, (src i).Nodup) :
    ∃ t, Band src W i x y t := by
  let u := block src W i x
  let v := block src W i y
  have high : (src i).length ≤ n := by
    rw [← List.toFinset_card_of_nodup (ss i)]
    simpa using card_le_univ (src i).toFinset
  have top : v ≤ n := (Nat.div_le_self _ W).trans ((List.idxOf_le_length ..).trans high)
  have pos : 0 < v-u := Nat.sub_pos_of_lt ret.2.1
  have small := Nat.log_le_self 2 (v-u)
  have low : 2^Nat.log 2 (v-u) ≤ v-u := Nat.pow_log_le_self _ pos.ne'
  have cap := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (v-u)
  rw [pow_succ,mul_comm] at cap
  refine ⟨⟨Nat.log 2 (v-u),by omega⟩,?_⟩
  change u + 2^Nat.log 2 (v-u) ≤ v ∧ v < u + 2*2^Nat.log 2 (v-u)
  omega

/-- Possible witnesses at z may enter or leave that position. Both
ends lie in sel, while the entire route is allowed to use src. -/
def Incident (src sel : Family n p) (W k : ℕ) (i : Fin p) (z : Fin n)
    (t : Fin (n+1)) (a : List (Fin p)) :=
  ∃ x ∈ sel i, ∃ y ∈ sel i, (x = z ∨ y = z) ∧ Return src W k i x y a ∧ Band src W i x y t

def Mask (src sel : Family n p) (W k : ℕ) (i : Fin p) (z : Fin n)
    (B : Finset (Fin p)) (T : Finset (Fin (n+1))) :=
  ∀ t a, Incident src sel W k i z t a → t ∈ T ∨ ∃ j ∈ a, j ∈ B

def shade (src : Family n p) (W : ℕ) (i : Fin p) (z : Fin n) (t : Fin (n+1)) :=
  Shore.tint (block src W i z) (2^t.val)

theorem cover_of_masks (ss : ∀ i, (src i).Nodup)
    (sub : ∀ i, (sel i).Sublist (src i))
    (E : Fin p → Fin n → Finset (Fin p)) (S : Fin p → Fin n → Finset (Fin (n+1)))
    (off : ∀ i x, i ∉ E i x) (size : ∀ i x, (E i x).card ≤ h)
    (few : ∀ i, ∀ x ∈ sel i, (S i x).card ≤ b)
    (mask : ∀ i, ∀ x ∈ sel i, Mask src sel W k i x (E i x) (S i x)) :
    Cover src sel W k b h E S (shade src W) := by
  refine ⟨sub,off,size,few,?_⟩
  intro i x ox y oy a ret
  obtain ⟨t,band⟩ := ret.band ss
  rcases mask i x ox t a ⟨x,ox,y,oy,.inl rfl,ret,band⟩ with l|⟨j,on,bad⟩
  · rcases mask i y oy t a ⟨x,ox,y,oy,.inr rfl,ret,band⟩ with r|⟨j,on,bad⟩
    · exact .inr ⟨t,l,r,Shore.different (Nat.two_pow_pos _) band.1 band.2⟩
    exact .inl ⟨j,on,.inr bad⟩
  exact .inl ⟨j,on,.inl bad⟩

end OnlineReachabilityPreservers.Cove
