import Hierarchy.HopCross
set_option autoImplicit false
namespace Hierarchy.Hop.Outer
open Classical
open Product (Stage index index_val localVal live)
noncomputable section
variable {P Q V S X : Type} {d t r c : ℕ}
variable (B : Net P Q V d t r c) (F : Frame P S X (r+1))

variable [Inhabited V] {u v : Stage X V r} {n : ℕ}

theorem split_trip (w : Trip B F u v n) (hn : n < t) (h : u.1.val+1 = v.1.val) :
    ∃ x y i j, Trip B F u x i ∧ Trip B F y v j ∧ i+j=n ∧
      u.1 = x.1 ∧ y.1 = v.1 ∧ ∀ q, bonus B F q y ≤ bonus B F q x := by
  induction w with
  | nil => omega
  | up e =>
    cases e with
    | inner => simp at h
    | bridge hi ok =>
      exact ⟨_,_,_,_,.nil _,.nil _,rfl,rfl,rfl,fun q => bridge_drop B F q hi ok⟩
  | down e =>
    cases e with
    | inner => simp at h
    | @bridge i x a hi _ => rw [bridge_rise B hi x] at hn; omega
  | @join a z b i j p q ih jh =>
    have ha := (progress B F p (by omega)).1
    have hb := (progress B F q (by omega)).1
    by_cases e : a.1 = z.1
    · obtain ⟨x,y,l,m,u,v,g,s,t,hb⟩ := jh (by omega) (by omega)
      exact ⟨x,y,_,_,.join p u,v,by omega,e.trans s,t,hb⟩
    · obtain ⟨x,y,l,m,u,v,g,s,t,hb'⟩ := ih (by omega) (by omega)
      exact ⟨x,y,_,_,u,.join v q,by omega,s,t.trans (Fin.ext (by omega)),hb'⟩

variable [Inhabited S]

theorem one (w : Trip B F u v n) (hn : n < t) (eq : u.1 = v.1) :
    covered r c (bonus B F) u v n := by
  obtain ⟨ex,wt⟩ := inside B F w hn eq
  obtain ⟨A,hA,ha⟩ := (B.orient u.1).pack _ _ _ wt
  let owner : Q → S × Q := fun p =>
    (Function.invFun (fun s => F.pos s (B.ask p) u.1) u.2.1,p)
  refine ⟨A.image owner,Finset.card_image_le.trans hA,?_⟩
  intro q hq
  by_contra hb
  obtain ⟨a,b⟩ := separate B F q w hn hb
  have howner : owner q.2 = q := by
    unfold owner
    rw [a]
    refine Prod.ext ?_ rfl
    exact Function.leftInverse_invFun (F.start (B.ask q.2) u.1 (by omega)) q.1
  have hh := ha q.2 (fun h => hq (howner ▸ Finset.mem_image_of_mem owner h))
  simp only [cheap,bonus,a,b,↓reduceIte,amount,localVal,← eq] at hb
  dsimp only [cheap] at hh
  split at hb <;> simp at hb <;> omega

theorem pack (hc : 0 < c) (w : Trip B F u v n) :
    covered r (2*c) (bonus B F) u v n := by
  by_cases hn : n < t
  · have h := (progress B F w hn).1
    by_cases far : u.1.val + 2 ≤ v.1.val
    · apply sparse_gain (by omega)
      intro p q hp hq
      obtain ⟨xp,yp⟩ := separate B F p w hn hp
      obtain ⟨xq,yq⟩ := separate B F q w hn hq
      have he := Shortcut.rigidity F far (by omega) (xp.symm.trans xq) (yp.symm.trans yq)
      exact Prod.ext he.1 (B.inject he.2)
    by_cases e : u.1 = v.1
    · obtain ⟨A,hA,g⟩ := one B F w hn e
      refine ⟨A,by omega,fun q hq => ?_⟩
      have := g q hq
      unfold cheap at *
      omega
    obtain ⟨x,y,i,j,a,b,hij,ex,ey,hxy⟩ := split_trip B F w hn (by omega)
    obtain ⟨A,hA,g⟩ := one B F a (by omega) ex
    obtain ⟨D,hD,l⟩ := one B F b (by omega) ey
    refine ⟨A ∪ D,(Finset.card_union_le _ _).trans (by omega),?_⟩
    intro q hq
    have h1 := g q (fun z => hq (Finset.mem_union_left _ z))
    have h2 := l q (fun z => hq (Finset.mem_union_right _ z))
    have := hxy q
    unfold cheap at *
    rw [← hij,Nat.mul_add]
    omega
  · apply allCheap
    intro q
    have := (bonus_le B F q v).trans (Nat.mul_le_mul_left r (not_lt.mp hn))
    unfold cheap
    omega
end
end Hierarchy.Hop.Outer
