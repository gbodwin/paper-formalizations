import OnlineReachabilityPreservers.ZoneEmberKey

/-! Count crossings using only positive block numbers, with three independently indexed choices for each crossing. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open HalfCrossing AllCrossings
variable {mid : Fin p → List (Fin n)}

theorem perRow (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (part : ∀ i, (core i).Sublist (mid i))
    (free : HalfBridgeFree (Before rows) (h+4)) (ok : Supply rows mid core D L)
    (W : ℕ) (i : Fin p) :
    (starts core W h i).length * D * L * D ≤ ((core i).length/W)*p := by
  classical
  let S := (starts core W h i).toFinset
  have use (y : S) : y.val ∈ core i ∧ Cross core W i y.val h :=
    mem_starts.mp (List.mem_toFinset.mp y.property)
  choose f hf using fun y : S => ok _ _ (use y).1
  choose g hg using fun y d => hf y d
  choose r hr using fun y d t => hg y d t
  have pos (y : S) : 0 < block core W i y.val := by
    obtain ⟨_,_,_,_,_,_,_,lt⟩ := (use y).2
    exact Nat.zero_lt_of_lt lt
  let slot (y : S) : Fin ((core i).length/W) :=
    ⟨block core W i y.val-1,by
      have le : block core W i y.val ≤ (core i).length/W :=
        Nat.div_le_div_right (List.idxOf_lt_length_of_mem (use y).1).le
      have := pos y
      omega⟩
  let key : ((↥S × Fin D) × Fin L) × Fin D → Fin ((core i).length/W) × Fin p :=
    fun ⟨⟨⟨y,d⟩,t⟩,e⟩ => (slot y,r y d t e)
  have inj : Function.Injective key := by
    rintro ⟨⟨⟨y,d⟩,t⟩,e⟩ ⟨⟨⟨u,a⟩,m⟩,b⟩ eq
    have ⟨sl,last⟩ : slot y = slot u ∧ r y d t e = r u a m b := Prod.mk.inj eq
    have same : block core W i y.val = block core W i u.val := by
      have q : block core W i y.val-1 = block core W i u.val-1 := congrArg Fin.val sl
      have := pos y
      have := pos u
      omega
    have mark := hr u a m b
    rw [← last] at mark
    obtain ⟨yy,jj,zz⟩ := (hr y d t e).unique ss sub part free mark (use y).2 (use u).2 same
    obtain rfl := Subtype.ext yy
    obtain rfl := (f y).injective jj
    obtain rfl := (g y d).injective zz
    rw [(r y d t).injective last]
  have nd : (starts core W h i).Nodup := List.filter_sublist.nodup ((sub i).nodup (ss i))
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,S,
    List.toFinset_card_of_nodup nd] using Fintype.card_le_of_injective key inj

theorem count (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (part : ∀ i, (core i).Sublist (mid i))
    (free : HalfBridgeFree (Before rows) (h+4)) (ok : Supply rows mid core D L)
    (space : (∑ i, (core i).length) ≤ p*W) (pos : 0 < W) :
    (∑ i, (starts core W h i).length)*D*L*D ≤ p^2 := by
  have t : (∑ i, (core i).length/W) ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [sum_mul]
    exact (sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)).trans space
  have bound := sum_le_sum (s := univ) fun i _ => perRow ss sub part free ok W i
  simp only [← sum_mul] at bound
  exact bound.trans ((Nat.mul_le_mul_right p t).trans_eq (sq _).symm)

end OnlineReachabilityPreservers.Detour.Ember
