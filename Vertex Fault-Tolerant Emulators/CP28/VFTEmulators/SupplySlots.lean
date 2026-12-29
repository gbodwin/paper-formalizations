import VFTEmulators.Encoding

namespace VFTEmulators
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {b k j : ℕ} {h g : List (Sym2 V)} {uv : V × V}

local notation "B" => BucketV b h
local notation "J" => partitioned b h
local notation "π" => owner b h
local notation "proj" => projectEdge (owner b h)

theorem slot_exists (hb : 0 < b) (pre : g <+: h) {p : List (Sym2 B)}
    (ep : endsAt J π p uv) (old : ∀ a ∈ p, proj a ∈ g)
    (len : p.length = j) (hj : 0 < j) (le : j ≤ k) (suffix : Fin (k-j) → Fin b) :
    ∃ q : Slot V b k, q ∈ issued b k g ∧ bill g q = uv ∧
      spellSlot g q (p.map proj) ∧ (List.ofFn q.2.2.2).drop (j-1) = List.ofFn suffix := by
  classical
  obtain ⟨x,y,t,rfl⟩ := ep
  cases p with
  | nil => simp at len; omega
  | cons e p =>
    obtain ⟨z,rfl,edge,tail⟩ := t.front
    rw [List.length_cons] at len
    have mem := old s(x,z) (by simp)
    obtain ⟨is,sz,ok,sp⟩ := make_word hb pre tail (fun a ha => old a (List.mem_cons_of_mem _ ha))
      edge.2 (by simp) mem
    obtain ⟨word,eq⟩ := word_exists (n := k-1) (is ++ List.ofFn suffix)
      (by rw [List.length_append,List.length_ofFn]; omega)
    obtain ⟨dir,orient⟩ := dir_pair (π x) (π z)
    let q : Slot V b k := (proj s(x,z),dir,⟨is.length,by omega⟩,word)
    have d : directed q.1 q.2.1 = (π x,π z) := by
      change directed (proj s(x,z)) dir = _
      rw [proj_pair,orient]
    have take : (List.ofFn q.2.2.2).take q.2.2.1.val = is := by
      change (List.ofFn word).take is.length = _
      rw [eq,List.take_left]
    have read : readSlot g q = some (π x,π y) := by
      rw [read_eq (q := q) mem,d,take]
      exact congrArg (Option.map (Prod.mk (π x))) ok
    refine ⟨q,?_,by rw [bill,read]; rfl,⟨p.map proj,rfl,?_⟩,?_⟩
    · unfold issued
      exact mem_filter.mpr ⟨mem_product.mpr ⟨List.mem_toFinset.mpr mem,mem_univ _⟩,
        g,List.prefix_refl _,by rw [read]; rfl⟩
    · rw [d,take]
      exact sp
    · change (List.ofFn word).drop (j-1) = _
      rw [eq,show j-1 = is.length by omega,List.drop_left]

variable [Fintype V] {G : Graph V} {w : Weight V} {f t T : ℕ} {s : Ledger V}

theorem slot_capacity (hb : 0 < b) (pre : s.1 <+: h)
    (rec0 : Recorded G w f t T (localCharges b k) s)
    (P : Finset (List (Sym2 B))) (ep : ∀ p ∈ P, endsAt J π p uv)
    (old : ∀ p ∈ P, ∀ a ∈ p, proj a ∈ s.1)
    (len : ∀ p ∈ P, p.length = j) (hj : 0 < j) (le : j ≤ k) :
    P.card*b^(k-j) ≤ s.2 uv := by
  classical
  let D := P ×ˢ (univ : Finset (Fin (k-j) → Fin b))
  let R := (issued b k s.1).filter fun q => bill s.1 q = uv
  have get : ∀ u ∈ D, ∃ q ∈ R, spellSlot s.1 q (u.1.map proj) ∧
      (List.ofFn q.2.2.2).drop (j-1) = List.ofFn u.2 := by
    intro u hu
    have m := (mem_product.mp hu).1
    obtain ⟨q,mem,eq,hit,drop⟩ := slot_exists hb pre (ep _ m) (old _ m) (len _ m) hj le u.2
    exact ⟨q,mem_filter.mpr ⟨mem,eq⟩,hit,drop⟩
  choose send sendMem spell drop using get
  let pack : ↥D → ↥R := fun u => ⟨send u.val u.property,sendMem _ _⟩
  have inside : ∀ u ∈ D, ∀ e ∈ u.1, e ∈ J := by
    intro u hu
    obtain ⟨x,y,path,_⟩ := ep _ (mem_product.mp hu).1
    exact path.inside
  have inj : Function.Injective pack := by
    intro u v eq
    have same : send u.val u.property = send v.val v.property := congrArg Subtype.val eq
    have sp := spell _ u.property
    have tail := drop _ u.property
    rw [same] at sp tail
    exact Subtype.ext (Prod.ext
      (map_inj_on (partitioned_unique b h) (inside _ u.property) (inside _ v.property)
        (spell_unique sp (spell _ v.property)))
      (List.ofFn_injective (tail.symm.trans (drop _ v.property))))
  rw [charges_exact rec0]
  simpa only [Fintype.card_coe,D,card_product,card_univ,Fintype.card_fun,
    Fintype.card_fin] using Fintype.card_le_of_injective pack inj

end
end VFTEmulators
