import RestorableShortestPaths.DelayBuckets

/-! # Earliest delay among a variable number of valid copies

For a long input tuple rotate an h-word window through every starting
position. Every global minimum lies in h windows. The window distributions
are uniform, which bounds the mass of any bucket by the length ratio
times its mass for exactly h samples. This proof also covers ties.
-/

namespace RestorableShortestPaths.Schedule.Buckets

variable {h l N : Nat}

theorem restriction_bound (f : Fin h → Fin l) (hi : Function.Injective f)
    (B : Finset (Fin h → Fin N)) :
    (Finset.univ.filter fun a : Fin l → Fin N => (fun i => a (f i)) ∈ B).card ≤
      B.card*N^(l-h) := by
  classical
  let I := Finset.univ.image f
  let enc (a : Fin l → Fin N) : (Fin h → Fin N) × (↥(Iᶜ) → Fin N) :=
    (fun i => a (f i),fun j => a j.val)
  let T := Finset.univ.filter fun a : Fin l → Fin N => (fun i => a (f i)) ∈ B
  have hm : ∀ a ∈ T, enc a ∈ B ×ˢ (Finset.univ : Finset (↥(Iᶜ) → Fin N)) :=
    fun a ha => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).2,Finset.mem_univ _⟩
  have he : Function.Injective enc := by
    intro a b hab
    funext x
    by_cases hx : x ∈ I
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact congrFun (congrArg Prod.fst hab) i
    · exact congrFun (congrArg Prod.snd hab) ⟨x,Finset.mem_compl.mpr hx⟩
  have hc := Finset.card_le_card_of_injOn enc hm he.injOn
  have hI : I.card = h := by simp [I,Finset.card_image_of_injective _ hi]
  simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Finset.card_compl,hI,T] using hc

variable [NeZero h] [NeZero l]

def window (hh : h ≤ l) (a : Fin l → Fin N) (u : Fin l) (i : Fin h) :=
  a (u+i.castLE hh)

theorem minimum_le (a : Fin h → Fin N) (i : Fin h) : minimum a ≤ a i :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

private theorem win_min (hh : h ≤ l) (a : Fin l → Fin N) {j : Fin l}
    (hj : a j = minimum a) (i : Fin h) :
    minimum (window hh a (j-i.castLE hh)) = minimum a := by
  have he : window hh a (j-i.castLE hh) i = a j := by simp [window]
  apply le_antisymm
  · simpa only [he,hj] using minimum_le (window hh a (j-i.castLE hh)) i
  · obtain ⟨k,hk⟩ := attained (window hh a (j-i.castLE hh))
    rw [← hk]
    exact minimum_le a _

private theorem min_windows (hh : h ≤ l) (B : Finset (Fin N)) (a : Fin l → Fin N)
    (ha : minimum a ∈ B) :
    h ≤ (Finset.univ.filter (fun u => minimum (window hh a u) ∈ B)).card := by
  classical
  obtain ⟨j,hj⟩ := attained a
  let f (i : Fin h) := j-i.castLE hh
  have hi : Function.Injective f := by
    intro x y he
    have hc : x.castLE hh = y.castLE hh := sub_right_inj.mp he
    exact Fin.ext (congrArg (@Fin.val l) hc)
  have hc := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin h)))
    (t := Finset.univ.filter (fun u => minimum (window hh a u) ∈ B)) f
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [f,win_min hh a hj] using ha⟩)
    hi.injOn
  simpa using hc

theorem min_compare (hh : h ≤ l) (B : Finset (Fin N)) :
    (Finset.univ.filter fun a : Fin l → Fin N => minimum a ∈ B).card * h ≤
      l * ((Finset.univ.filter fun a : Fin h → Fin N => minimum a ∈ B).card * N^(l-h)) := by
  classical
  let S := Finset.univ.filter (fun a : Fin l → Fin N => minimum a ∈ B)
  let T := Finset.univ.filter (fun a : Fin h → Fin N => minimum a ∈ B)
  let C (a : Fin l → Fin N) (u : Fin l) : Nat := if minimum (window hh a u) ∈ B then 1 else 0
  have hA (a : Fin l → Fin N) (ha : a ∈ S) : h ≤ ∑ u, C a u := by
    simpa [C] using min_windows hh B a (Finset.mem_filter.mp ha).2
  have hW (u : Fin l) : ∑ a, C a u ≤ T.card * N^(l-h) := by
    let f (i : Fin h) := u+i.castLE hh
    have hi : Function.Injective f := fun x y he => Fin.ext (congrArg (@Fin.val l) (add_left_cancel he :
      x.castLE hh = y.castLE hh))
    have he := restriction_bound (N := N) f hi T
    apply le_trans _ he
    simp only [C,Finset.sum_boole]
    apply Finset.card_le_card
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp ha).2⟩⟩
  calc
    _ = ∑ _a ∈ S, h := by simp [S]
    _ ≤ ∑ a ∈ S, ∑ u, C a u := Finset.sum_le_sum hA
    _ ≤ ∑ a, ∑ u, C a u := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ u, ∑ a, C a u := Finset.sum_comm
    _ ≤ ∑ _u : Fin l, T.card*N^(l-h) := Finset.sum_le_sum (fun i _ => hW i)
    _ = _ := by simp [T]

/-- Using at least Q*h values per center makes the discretization atom
at most one fair bucket. Between h and 8h eligible copies then give
point probability at most 16/Q, uniformly in the eligible set size. -/
theorem earliest_mass [NeZero N] (hh : h ≤ l) (hlen : l ≤ 8*h) (Q z : Nat) (hQ : Q*h ≤ N) :
    (Finset.univ.filter (fun a : Fin l → Fin N => delay h N Q (minimum a) = z)).card * Q ≤
      16*N^l := by
  classical
  let B := Finset.univ.filter fun x : Fin N => delay h N Q x = z
  let small := (Finset.univ.filter fun a : Fin h → Fin N => delay h N Q (minimum a) = z).card
  let large := (Finset.univ.filter fun a : Fin l → Fin N => delay h N Q (minimum a) = z).card
  have hc : large*h ≤ l*(small*N^(l-h)) := by
    simpa [large,small,B] using min_compare hh B
  have ha : Q*(h*N^(h-1)) ≤ N^h := by
    rw [← Nat.mul_assoc]
    apply (Nat.mul_le_mul_right _ hQ).trans
    rw [← Nat.pow_succ',show (h-1).succ = h by have := NeZero.pos h;omega]
  have hb : Q*small ≤ 2*N^h := (bucket_minimum (h := h) (N := N) Q z).trans (by omega)
  change large*Q ≤ _
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos h)
  calc
    _ = large*h*Q := by ring
    _ ≤ (l*(small*N^(l-h)))*Q := Nat.mul_le_mul_right _ hc
    _ = l*((Q*small)*N^(l-h)) := by ring
    _ ≤ (8*h)*(2*N^h*N^(l-h)) := Nat.mul_le_mul hlen (Nat.mul_le_mul_right _ hb)
    _ = h*(16*(N^h*N^(l-h))) := by ring
    _ = _ := by rw [← Nat.pow_add,Nat.add_sub_of_le hh]

end RestorableShortestPaths.Schedule.Buckets
