import OriginBypass
set_option autoImplicit false
namespace Bridge.Clean.Origin.Fork
variable {t i j q r x y k : Nat}

theorem cover (m : x<size t) : ∃ q, inc (rows t) q x := by
  unfold size at m
  by_cases a : x<4
  · refine ⟨0,incidence.mpr ⟨by decide,if x<2 then t+3+x else t+(x-1),?_,?_⟩⟩
    · unfold len;grind
    unfold point;grind
  by_cases b : x≤4+t
  · refine ⟨0,incidence.mpr ⟨by decide,x-4,?_,?_⟩⟩
    · unfold len;omega
    unfold point;grind
  by_cases c : x≤7+2*t
  · refine ⟨1,incidence.mpr ⟨by decide,x-(5+t),?_,?_⟩⟩
    · unfold len;omega
    unfold point;grind
  refine ⟨2,incidence.mpr ⟨by decide,if x=8+2*t then 0 else x-(7+2*t),?_,?_⟩⟩
  · unfold len;grind
  unfold point;grind

theorem degree (m : x<size t) : 1 ≤ mass (rows t) Prod.snd x ∧
    mass (rows t) Prod.snd x ≤ 3 := by
  obtain ⟨q,i⟩ := cover m
  refine ⟨List.length_pos_of_mem ((sel (x:=(q,x))).mpr ⟨i,rfl⟩),?_⟩
  have a := data t
  rw [← List.length_range (n:=3)]
  exact cardMap (f:=Prod.fst) (sub.nodup a.nd) _
    (fun z u => a.row _ (sel.mp u).1)
    (fun _ u _ v e => Prod.ext e ((sel.mp u).2.trans (sel.mp v).2.symm))

theorem lengths (m : q<3) : mass (rows t) Prod.fst q=len t := by
  have e : (row t q).length=len t := by simp [row]
  rw [←e]
  apply Nat.le_antisymm
  · apply (sub.nodup (data t).nd).length_le_of_subset
    rintro ⟨r,y⟩ i
    exact rowMem.mpr ⟨(sel.mp i).2,(incidence.mp (sel.mp i).1).2⟩
  apply labelND.length_le_of_subset
  rintro ⟨r,y⟩ i
  obtain ⟨a,b⟩ := rowMem.mp i
  exact sel.mpr ⟨incidence.mpr ⟨by omega,b⟩,a⟩

theorem distinct (a : q<3) (b : r<3) (e : point t q 0=point t r 0) : q=r := by
  unfold point at e
  grind

theorem near {U : Nat} (a : Feasible false (size t) 3 k U) : U ≤ 3*(rows t).length := by
  obtain ⟨_,_,_,_,_,_,_,_,d,_,l,v,m⟩ := a
  have h := d.area
  rw [l,v,m] at h
  simp only [rows,row,List.length_append,List.length_map,List.length_range]
  unfold size len at *
  omega

theorem obstruction (C N : Nat) :
    ∃ t, N ≤ len t ∧ Data (edge t) (rows t) (List.range 3) (List.range (size t)) ∧
      (∀ k, Free (edge t) All k) ∧ First (edge t) (rows t) (src t) ∧
      (∀ q r, q<3 → r<3 → point t q 0=point t r 0 → q=r) ∧
      (∀ q, q<3 → mass (rows t) Prod.fst q=len t) ∧
      (∀ x, x<size t → 1≤mass (rows t) Prod.snd x ∧ mass (rows t) Prod.snd x≤3) ∧
      (∀ k U, Feasible false (size t) 3 k U → U ≤ 3*(rows t).length) ∧
      (∀ x y, solution t x y → graph t x y) ∧
      (∀ q, q<3 → Reach (solution t) (point t q 0) (size t+q)) ∧
      (∀ i k, Segment t i k → C*(k+1) < len t) := by
  refine ⟨N+2*C,by unfold len;omega,data _,ordinary _,first _,fun _ _ => distinct,
    fun _ => lengths,fun _ => degree,fun _ _ => near,fun _ _ h => h.1,serve _,?_⟩
  intro i k g
  have p := Nat.mul_le_mul_left C (show k+1≤2 by have := tiny g;omega)
  unfold len;omega

end Bridge.Clean.Origin.Fork
