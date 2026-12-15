import OnlineReachabilityPreservers.CedarTurns

/-! On the short side two nonadjacent path parameters can agree. Their positive gaps never wrap modulo q. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {K : Type*} [Field K] {f : K →+* K} (h : Period f)
variable {q : ℕ}

def tick (f : K →+* K) (i : Fin q) : Fixed f := (i.val : Fixed f)

theorem gap [CharP K q] {i j : Fin q} (lt : i < j) : tick f j - tick f i ≠ 0 := by
  have iv : i.val < j.val := lt
  intro e
  have h := e
  unfold tick at h
  rw [← Nat.cast_sub iv.le,CharP.cast_eq_zero_iff (Fixed f) q] at h
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h

theorem pair [CharP K q] {i j k l : Fin q} (ij : i < j) (jk : j < k) (kl : k < l) :
    tick f j - tick f i + (tick f l - tick f k) ≠ 0 := by
  intro e
  have h := e
  unfold tick at h
  rw [← Nat.cast_sub (Fin.le_def.mp ij.le),← Nat.cast_sub (Fin.le_def.mp kl.le),
    ← Nat.cast_add,CharP.cast_eq_zero_iff (Fixed f) q] at h
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h

theorem short [CharP K q] (odd : (2:K) ≠ 0) :
    Tests (fun (x : K) (i : Fin q) => ray h (tick f i) x) := by
  constructor
  · intro x y i j ij xy eq
    unfold step at eq
    rw [ray_sub,ray_sub] at eq
    exact xy (ray_inj h (gap ij) eq)
  · intro x y z i j k ij jk xy yz xz eq
    unfold step at eq
    rw [ray_sub,ray_sub,ray_sub] at eq
    apply triangle h odd (a := tick f j-tick f i) (b := tick f k-tick f j)
      (c := tick f i-tick f k) (gap ij) xy xz (by abel)
    rw [eq,ray_add,sub_add_sub_cancel,sub_self,ray_zero]
  · intro x y z w i j k l ij jk kl xy yz zw xw eq
    unfold step at eq
    rw [ray_sub,ray_sub,ray_sub,ray_sub] at eq
    by_cases same : x = z
    · subst z
      apply triangle h odd (a := tick f j-tick f i+(tick f l-tick f k))
        (b := tick f k-tick f j) (c := tick f i-tick f l) (pair ij jk kl) xy xw (by abel)
      rw [← ray_add,add_right_comm _ (ray h (tick f l-tick f k) x),eq,ray_add,sub_add_sub_cancel,sub_self,ray_zero]
    apply isolate h odd (a := tick f j-tick f i) (b := tick f k-tick f j)
      (c := tick f l-tick f k) (d := tick f i-tick f l) (gap ij) xy same xw (by abel)
    rw [eq,ray_add,sub_add_sub_cancel,sub_self,ray_zero]

end OnlineReachabilityPreservers.Cedar
