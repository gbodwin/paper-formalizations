import VFTEmulators.WalkTable
namespace VFTEmulators.Dual
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V}
    {b k f d : ℕ} {s : Ledger V} {h : List (Sym2 V)} {p : V × V}

omit [Fintype V] in
theorem issued_read (q : Slot V b k)  :
    (∃ l : List (Sym2 V), l <+: h ∧ (readSlot l q).isSome) ∧ bill h q = p ↔
    readSlot h q = some p := by
  constructor
  · rintro ⟨⟨l,pre,hp⟩,eq⟩
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hp
    have mem : q.1 ∈ l := by
      by_contra n
      simp [readSlot,n] at ha
    have e := read_stable pre mem ha
    simp [bill,e] at eq
    exact e.trans (congrArg some eq)
  intro hit
  exact ⟨⟨h,List.prefix_refl _,by simp [hit]⟩,by simp [bill,hit]⟩

theorem dp_eq (h : List (Sym2 V)) (b k : ℕ) (p : V × V) :
    dp h b k p = ((issued b k h).filter fun q => bill h q = p).card := by
  classical
  rw [issued,filter_filter,card_filter,sum_product,dp]
  apply sum_congr rfl
  intro e he
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [padded,ite_sum_zero]
  apply sum_congr rfl
  intro u _
  let q : Slot V b k := (e,a,i,u)
  have m : q.1 ∈ h := List.mem_toFinset.mp he
  have aux := issued_read (h := h) (p := p) q
  rw [read_eq m] at aux
  obtain ⟨x,y⟩ := p
  simp only [q,Option.map_eq_some_iff,Prod.mk.injEq] at aux
  simp only [aux]
  split <;> simp_all

theorem correct_dp (good : Good G f k d s) : dp s.1 (16*k*d) k = s.2 := by
  funext p
  exact (dp_eq ..).trans (charges_exact good.1 p).symm

def recompute (h : List (Sym2 V)) (k d : ℕ) : Ledger V := (h,dp h (16*k*d) k)

def dpStep (f k d : ℕ) (h : List (Sym2 V)) (e : Sym2 V) : List (Sym2 V) × ℕ :=
  let p := orientation e
  let w := price (d^(k-1)) (dp h (16*k*d) k)
  let out := graphCover h.toFinset p.1 p.2 k w
  if p.1 = p.2 then (h,0) else
    (if ∑ i ∈ out.1, w i < 4*k*f*d^(k-1) then h ++ [e] else h,out.2)

theorem dpStep_eq (good : Good G f k d s) (e : Sym2 V) :
    dpStep f k d s.1 e = ((advance f k d s e).1.1,(advance f k d s e).2) := by
  dsimp only [dpStep,advance]
  rw [correct_dp good]
  split
  · rfl
  split <;> rfl

end
end VFTEmulators.Dual
