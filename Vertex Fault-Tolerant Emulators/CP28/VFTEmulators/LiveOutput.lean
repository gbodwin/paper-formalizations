import VFTEmulators.LivePrefix
namespace VFTEmulators.Live.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (c : Coins V d) {a e : Sym2 V} {p : V × V}

def bound := X.S f c ∪ (Bet.hits (X.trials f) c).image (fun k => s(k.2.1,k.2.2))

theorem extra (ins : e ∈ X.S f c) :
    pairs d (toss c) ((X.pre f c e).1 ++ [e]) (orientation e).1 (orientation e).2
      (X.fault f c e) ⊆ X.bound f c := by
  intro b hb
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hb
  simp only [mem_filter,mem_univ,true_and,orient_eq,List.toFinset_append,List.toFinset_cons,
    List.toFinset_nil] at hp
  obtain ⟨ne,fx,fy,⟨nx,hx⟩,⟨ny,hy⟩,hit⟩ := hp
  let u := (orientation e).1
  let v := (orientation e).2
  have sub : (X.pre f c e).1.toFinset ∪ insert e ∅ ⊆ X.S f c :=
    union_subset (fun a h => (((X.viewAt f c (X.input f c ins)).1 a).mp h).1)
      (insert_subset ins (empty_subset _))
  by_cases ex : x = v
  · exact mem_union_left _ (ex.symm ▸ (show s(v,y) ∈ X.S f c from sub hy))
  by_cases ey : y = u
  · change s(x,y) ∈ X.bound f c
    rw [ey,Sym2.eq_swap]
    exact mem_union_left _ (sub hx)
  have oldx := (mem_union.mp hx).resolve_right (by
    simp only [mem_insert,notMem_empty,or_false]
    intro h
    have eq := Sym2.eq_iff.mp (h.trans (orient_eq e).symm)
    exact ex (eq.elim And.right (fun t => (nx t.2.symm).elim)))
  have oldy := (mem_union.mp hy).resolve_right (by
    simp only [mem_insert,notMem_empty,or_false]
    intro h
    have eq := Sym2.eq_iff.mp (h.trans (orient_eq e).symm)
    exact ey (eq.elim (fun t => (ny t.2.symm).elim) And.right))
  apply mem_union_right
  exact mem_image.mpr ⟨(e,x,y),mem_filter.mpr ⟨(X.testAt f c (X.input f c ins) x y).mpr
    ⟨⟨_,X.chosen f c ins⟩,⟨nx,oldx⟩,fx,⟨ny,oldy⟩,fy,ne⟩,hit⟩,rfl⟩

theorem contain (l r : List (Sym2 V)) (eq : X.order = l ++ r) :
    (X.state f c l).2 ⊆ X.bound f c →
    algorithm1 X.G X.W f d (toss c) ⊆ X.bound f c := by
  induction r generalizing l with
  | nil =>
    simp only [List.append_nil] at eq
    subst l
    exact id
  | cons e r ih =>
    intro prev
    apply ih (l ++ [e]) (by simpa using eq)
    have nd : X.order.Nodup := (ordered X.G X.W).2.1
    rw [eq] at nd
    have ne : e ∉ l := fun m => (List.nodup_append.mp nd).2.2 e m _ (by simp) rfl
    have old : X.past e = l := by simp [past,rank,eq,List.idxOf_append_of_notMem ne]
    have st : X.state f c (l ++ [e]) = X.next f c (X.pre f c e) e := by
      simp [pre,state,old,List.foldl_append]
    rw [st]
    have he : e ∈ X.G := ((ordered X.G X.W).2.2 e).mp (show e ∈ X.order by rw [eq];simp)
    have small : (X.pre f c e).2 ⊆ X.bound f c := by rw [pre,old];exact prev
    by_cases ins : e ∈ X.S f c
    · rw [X.pushed f c ins]
      exact union_subset (insert_subset (mem_union_left _ ins) small) (X.extra f c ins)
    have no := mt (X.viewAt f c he).2.mpr ins
    unfold Can at no
    unfold next step
    dsimp only
    rw [dite_eq_right no]
    exact small

theorem output_size :
    (algorithm1 X.G X.W f d (toss c)).card ≤ (X.S f c).card + (Bet.hits (X.trials f) c).card :=
  (card_le_card (X.contain f c [] X.order rfl (empty_subset _))).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem total :
    (X.trials f c).card = mu (X.S f c) X.rank (X.fault f c) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := X.S f c)
    (fun i hi => (mem_filter.mp hi).2.1)]
  apply sum_congr rfl
  intro a ha
  rw [← card_image_of_injective _ (show Function.Injective (fun p : V × V => (a,p)) from fun _ _ eq => (Prod.mk.inj eq).2)]
  congr 1
  ext ⟨i,p⟩
  by_cases h : i = a
  · subst i; simp [trials,ha]
  simp [h,Ne.symm h]

theorem cubic (hf : 1 ≤ f) (hn : 0 < Fintype.card V) :
    (X.S f c).card ≤ 8*Fintype.card V*f ∨
    (X.S f c).card^3 ≤ 128*(Fintype.card V)^2*(X.trials f c).card := by
  rw [X.total]
  exact lemma_2_6 (fun x y h => X.simple x y (X.input f c h)) (X.inj f c)
    (fun _ h => (X.chosen f c h).1) hf hn

end
end VFTEmulators.Live.Input
