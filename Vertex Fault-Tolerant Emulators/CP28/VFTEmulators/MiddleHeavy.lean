import VFTEmulators.Alternating

namespace VFTEmulators
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V} {w : Sym2 V → ℕ}
  {d f : ℕ} {e : Sym2 V} {F : Sym2 V → Finset V} {x y : V}
local notation "N" => Fintype.card V

def before (G : Graph V) (w : Sym2 V → ℕ) (e : Sym2 V) (x : V) :=
  (nbr G x).filter fun y => w s(x,y) < w e

def early (G : Graph V) (w : Sym2 V → ℕ) (d : ℕ) (x : V) :=
  G.filter fun e => x ∈ e ∧ (before G w e x).card < d

theorem early_bound (hg : LoopFree G) (hw : Set.InjOn w ↑G) (d : ℕ) (x : V) :
    (early G w d x).card ≤ d := by
  let A := early G w d x
  by_cases h : A.Nonempty
  · obtain ⟨a,ha,top⟩ := A.exists_max_image w h
    obtain ⟨am,_,small⟩ := mem_filter.mp ha
    have sub : A.erase a ⊆ (before G w a x).image (Sym2.mk x) := by
      intro b hb
      obtain ⟨ne,mem⟩ := mem_erase.mp hb
      obtain ⟨bg,hx,_⟩ := mem_filter.mp mem
      have lt := lt_of_le_of_ne (top b mem) (fun eq => ne (hw bg am eq))
      have ex : ∃ z, b = s(x,z) := by
        induction b using Sym2.ind with
        | _ u v =>
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact ⟨_,rfl⟩
          exact ⟨_,Sym2.eq_swap⟩
      obtain ⟨z,rfl⟩ := ex
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_nbr.mpr ⟨hg _ _ bg,bg⟩,lt⟩,rfl⟩
    have sz := (card_le_card sub).trans card_image_le
    change A.card ≤ d
    have := card_erase_add_one ha
    omega
  change A.card ≤ d
  rw [not_nonempty_iff_eq_empty.mp h]
  simp

def side (G : Graph V) (w : Sym2 V → ℕ) (F : Sym2 V → Finset V)
    (e : Sym2 V) (x : V) := before G w e x \ F e

/-- One orientation per middle edge. A surviving ordered pair determines a unique walk. -/
def middles (G : Graph V) (w : Sym2 V → ℕ) (F : Sym2 V → Finset V)
    (e : Sym2 V) : Finset (V × V) :=
  ((side G w F e (orientation e).1) ×ˢ
   (side G w F e (orientation e).2)).filter fun p => p.1 ≠ p.2

def mu (G : Graph V) (w : Sym2 V → ℕ) (F : Sym2 V → Finset V) :=
  ∑ e ∈ G, (middles G w F e).card

theorem middle_iff {u v : V} (ho : orientation e = (u,v)) :
    (x,y) ∈ middles G w F e ↔
      Adj G u x ∧ w s(u,x) < w e ∧ x ∉ F e ∧
      Adj G v y ∧ w s(v,y) < w e ∧ y ∉ F e ∧ x ≠ y := by
  simp [middles,side,before,ho,and_assoc]

theorem distinct_middle {u v : V} (ho : orientation e = (u,v)) (he : e ∈ G)
    (hg : LoopFree G) (h : (x,y) ∈ middles G w F e) : [x,u,v,y].Nodup := by
  obtain ⟨a,ha,_,b,hb,_,ne⟩ := (middle_iff ho).mp h
  have eq := orient_eq e
  rw [ho] at eq
  change s(u,v) = e at eq
  have xy : x ≠ v := fun same => by rw [same,eq] at ha; exact lt_irrefl _ ha
  have yu : y ≠ u := fun same => by rw [same,Sym2.eq_swap,eq] at hb; exact lt_irrefl _ hb
  have uv := hg u v (eq.symm ▸ he)
  simp [ne,xy,Ne.symm yu,Ne.symm a.1,b.1,uv]

theorem middle_count (hF : (F e).card ≤ f)
    (a : d ≤ (before G w e (orientation e).1).card)
    (b : d ≤ (before G w e (orientation e).2).card) :
    (d-f-1)^2 ≤ (middles G w F e).card := by
  let L := side G w F e (orientation e).1
  let R := side G w F e (orientation e).2
  let S := fun x => (R.erase x).image fun y => (x,y)
  have l : d-f-1 ≤ L.card := (le_trans (by omega) (le_card_sdiff (F e)
    (before G w e (orientation e).1)))
  have r : d-f ≤ R.card := (le_trans (by omega) (le_card_sdiff (F e)
    (before G w e (orientation e).2)))
  have disj : (L : Set V).PairwiseDisjoint S := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨a',_,eq⟩ := mem_image.mp hj
    exact ne (congrArg Prod.fst eq.symm)
  have sub : L.biUnion S ⊆ middles G w F e := by
    intro z hz
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,(mem_erase.mp hy).2⟩,Ne.symm (mem_erase.mp hy).1⟩
  apply le_trans _ (card_le_card sub)
  rw [card_biUnion disj,pow_two]
  apply le_trans (Nat.mul_le_mul_right _ l)
  have h : ∀ x ∈ L, d-f-1 ≤ (S x).card := by
    intro x _
    dsimp [S]
    rw [card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
    by_cases hx : x ∈ R
    · have := card_erase_add_one hx
      omega
    rw [erase_eq_of_notMem hx]
    omega
  simpa using (sum_le_sum h)

theorem middle_bound (hg : LoopFree G) (hw : Set.InjOn w ↑G)
    (hF : ∀ e ∈ G, (F e).card ≤ f) (d : ℕ) :
    (G.card - N*d)*(d-f-1)^2 ≤ mu G w F := by
  let B := univ.biUnion (early G w d)
  have hb : B.card ≤ N*d := card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ d (fun x _ => early_bound hg hw d x)).trans (by simp))
  have le : G.card - N*d ≤ (G \ B).card := le_trans
    (Nat.sub_le_sub_left hb _) (le_card_sdiff ..)
  apply (Nat.mul_le_mul_right _ le).trans
  have h : ∀ e ∈ G \ B, (d-f-1)^2 ≤ (middles G w F e).card := by
    intro e he
    obtain ⟨a,b⟩ := mem_sdiff.mp he
    have late : ∀ x ∈ e, d ≤ (before G w e x).card := by
      intro x hx
      exact le_of_not_gt fun lt => b (mem_biUnion.mpr
        ⟨x,mem_univ _,mem_filter.mpr ⟨a,hx,lt⟩⟩)
    apply middle_count (hF _ a)
    · apply late
      have q := (show (orientation e).1 ∈ s((orientation e).1,(orientation e).2) by simp)
      rw [orient_eq e] at q
      exact q
    · apply late
      have q := (show (orientation e).2 ∈ s((orientation e).1,(orientation e).2) by simp)
      rw [orient_eq e] at q
      exact q
  have tot := sum_le_sum h
  rw [sum_const,Nat.nsmul_eq_mul] at tot
  exact tot.trans (sum_le_sum_of_subset sdiff_subset)

theorem lemma_2_6 (hg : LoopFree G) (hw : Set.InjOn w ↑G)
    (hF : ∀ e ∈ G, (F e).card ≤ f) (hf : 1 ≤ f) (hn : 0 < N) :
    G.card ≤ 8*N*f ∨ G.card^3 ≤ 128*N^2*mu G w F := by
  by_cases h : G.card ≤ 8*N*f
  · exact .inl h
  right
  let d := G.card / (2*N)
  have pos : 0 < 2*N := by omega
  have a : 2*(f+1) ≤ d := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have := Nat.mul_le_mul_left N hf
    nlinarith only [this,not_le.mp h]
  have b : 2*N*d ≤ G.card := Nat.mul_div_le _ _
  have left : G.card ≤ 2*(G.card-N*d) := by
    rw [mul_assoc] at b
    omega
  have right : G.card ≤ 8*N*(d-f-1) := by
    calc
      _ ≤ 2*N*(d+1) := (Nat.lt_mul_div_succ _ pos).le
      _ ≤ 2*N*(4*(d-f-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  calc
    _ = G.card * G.card^2 := by ring
    _ ≤ (2*(G.card-N*d)) * (8*N*(d-f-1))^2 := Nat.mul_le_mul left (Nat.pow_le_pow_left right _)
    _ = 128*N^2*((G.card-N*d)*(d-f-1)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (middle_bound hg hw hF d)

end
end VFTEmulators
