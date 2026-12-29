import Generate.Rows

namespace PolynomialVFT.Generate

def getRow (t : Array (List ℕ)) (x : ℕ) := t[x]?.getD []

def intersect (l r : List ℕ) := common (l.length+r.length) l r

variable {V I : Type} [Fintype V] {q : ℕ} [NeZero q]
variable {rank : V ≃ Fin (Fintype.card V)} {g : Plan} {h : I → V → ZMod q}
variable {e : I ≃ Fin g.keys}

/-- The executable plan has a bijective key indexing and agrees on all vertices. -/
def Matches (g : Plan) (rank : V ≃ Fin (Fintype.card V))
    (h : I → V → ZMod q) (e : I ≃ Fin g.keys) :=
  g.q = q ∧ ∀ j x, (g.eval (e j).val (rank x).val).1 = (h j x).val

theorem valid (a : Matches g rank h e) (x : V) :
    ∀ i < g.keys, (g.eval i (rank x).val).1 < g.q := by
  intro i hi
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  have he := a.2 j x
  rw [hj] at he
  exact he.trans_lt (a.1.symm ▸ ZMod.val_lt (h j x))

def number (e : I ≃ Fin g.keys) (s : I × ZMod q × ZMod q) :=
  addr q (e s.1).val s.2.1.val s.2.2.val

theorem unique (e : I ≃ Fin g.keys) : Function.Injective (number (q:=q) e) := by
  rintro ⟨i,b,c⟩ ⟨j,d,z⟩ eq
  obtain ⟨hi,hb,hc⟩ := digits_eq (ZMod.val_lt b) (ZMod.val_lt c)
    (ZMod.val_lt d) (ZMod.val_lt z) eq
  exact Prod.ext (e.injective (Fin.ext hi)) (Prod.ext (ZMod.val_injective q hb) (ZMod.val_injective q hc))

theorem row_exact (a : Matches g rank h e) (x : V) (z : ℕ) :
    z ∈ row g (rank x).val ↔ ∃ s, x ∈ bucketSets h s ∧ z = number e s := by
  simp only [row,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨i,hi,hm⟩
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have hj' : (e j).val = i := congrArg Fin.val hj
    rw [← hj',a.1,a.2] at hm
    obtain ⟨b,hb,c,hc,ne,hy,eq⟩ := (mem_chunk (ZMod.val_lt _)).mp hm
    have bv := ZMod.val_natCast_of_lt hb
    have cv := ZMod.val_natCast_of_lt hc
    refine ⟨(j,b,c),?_,by simp only [number,bv,cv,eq]⟩
    have hn : (b : ZMod q) ≠ (c : ZMod q) := by
      intro he
      exact ne (cv.symm.trans ((congrArg ZMod.val he.symm).trans bv))
    simp only [bucketSets,hn,ne_eq,not_false_eq_true,ite_true,pair,Finset.mem_filter,
      Finset.mem_univ,true_and]
    rcases hy with hy|hy
    · exact Or.inl (ZMod.val_injective _ (hy.symm.trans bv.symm))
    · exact Or.inr (ZMod.val_injective _ (hy.symm.trans cv.symm))
  · rintro ⟨⟨j,b,c⟩,hm,rfl⟩
    by_cases hn : b = c
    · simp [bucketSets,hn] at hm
    simp [bucketSets,hn,pair] at hm
    refine ⟨(e j).val,(e j).isLt,?_⟩
    rw [a.1,a.2]
    refine (mem_chunk (ZMod.val_lt _)).mpr ⟨_,b.val_lt,_,c.val_lt,
      (ZMod.val_injective _).ne (Ne.symm hn),?_,rfl⟩
    exact hm.imp (fun he => congrArg ZMod.val he.symm) (fun he => congrArg ZMod.val he.symm)

theorem table_at (g : Plan) (n x : ℕ) (hx : x < n) :
    getRow (table g n).toArray x = row g x := by
  simp [getRow,table,hx]

theorem contacts (a : Matches g rank h e) (x y : V) :
    let rows := (table g (Fintype.card V)).toArray
    let result := intersect (getRow rows (rank x).val) (getRow rows (rank y).val)
    result.2 ≤ 4*g.keys*g.q ∧ result.1.Nodup ∧
    ∀ z, z ∈ result.1 ↔ ∃ s, x ∈ bucketSets h s ∧ y ∈ bucketSets h s ∧ z = number e s := by
  dsimp only
  rw [table_at _ _ _ (rank x).isLt,table_at _ _ _ (rank y).isLt]
  obtain ⟨ht,hn,hm⟩ := common_spec _ _ _ (row_sorted (valid a x)) (row_sorted (valid a y)) le_rfl
  refine ⟨ht.trans ((Nat.add_le_add (row_size (valid a x)) (row_size (valid a y))).trans
    (le_of_eq (by ring))),hn,fun z => ?_⟩
  unfold intersect
  rw [hm,row_exact a,row_exact a]
  constructor
  · rintro ⟨⟨s,hs,rfl⟩,t,ht,he⟩
    obtain rfl := unique e he
    exact ⟨_,hs,ht,rfl⟩
  · rintro ⟨s,hs,ht,rfl⟩
    exact ⟨⟨_,hs,rfl⟩,_,ht,rfl⟩

end PolynomialVFT.Generate
