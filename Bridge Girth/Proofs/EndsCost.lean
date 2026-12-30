import ChargeLevels
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t : P} {x y z : V}

variable (F : Levels s E A b h)

def earlier (q t : P) (x : V) := ∃ u, joint s q t u ∧ E q u x ∧
  F.cell q t u = F.cell q t x

noncomputable def ticket (q t : P) (x : V) :=
  2*F.cell q t x + @ite Nat (earlier F q t x) (Classical.propDecidable _) 1 0

theorem opposite {i : Hit P V} (m : i ∈ meets s A)
    (no : ¬ middle F i) (w : joint s i.1.1 i.2.1 y) (e : E i.1.1 i.1.2 y)
    (eq : ticket F i.1.1 i.2.1 i.1.2 = ticket F i.1.1 i.2.1 y) : False := by
  have c : F.cell i.1.1 i.2.1 i.1.2 = F.cell i.1.1 i.2.1 y := by
    unfold ticket at eq
    split at eq <;> split at eq <;> omega
  have prev : earlier F i.1.1 i.2.1 y := ⟨_,(info m).2.1,e,c⟩
  have prev' : earlier F i.1.1 i.2.1 i.1.2 := by
    apply Classical.byContradiction; intro n
    simp only [ticket,ite_eq_right n,ite_eq_left prev,c] at eq
    omega
  obtain ⟨u,a,l,z⟩ := prev'
  exact no ⟨u,y,⟨a,w,l,e⟩,z,c.symm⟩

theorem uniqueTicket (L : Law E A s k) {i j : Hit P V}
    (mi : i ∈ meets s A) (mj : j ∈ meets s A)
    (a : ¬ middle F i) (c : ¬ middle F j)
    (l : label i = label j)
    (e : ticket F i.1.1 i.2.1 i.1.2 = ticket F j.1.1 j.2.1 j.1.2) : i=j := by
  obtain ⟨p,q⟩ := Prod.mk.inj l
  have u := (info mi).2.1
  have v := (info mj).2.1
  by_cases h : i.1.2=j.1.2
  · exact hitEq mi mj l h
  change i.1.1 = j.1.1 at p
  change i.2.1 = j.2.1 at q
  rw [← p,← q] at v e
  rcases L.sys.total u.1 v.1 h with f|f
  · exact False.elim (opposite F mi a v f e)
  rw [p,q] at u e
  rw [p] at f
  exact False.elim (opposite F mj c u f e.symm)

theorem cost (L : Law E A s k) (D : Data E s ps vs) :
    count (meets s A) (fun i => ¬ middle F i) ≤ (ps.length*ps.length)*(2*b) := by
  rw [← sqLength]
  apply capacity (select (meets s A) (fun i => ¬ middle F i)) label (square ps) (2*b)
  · intro i m
    have w := (info (sel.mp m).1).2.1
    exact inSquare.mpr ⟨D.row (_,_) w.1,D.row (i.2.1,i.1.2) w.2⟩
  intro z _
  apply Nat.le_trans _ (Nat.le_of_eq (List.length_range (n := 2*b)))
  apply cardMap (f := fun i => ticket F i.1.1 i.2.1 i.1.2)
    (sub.nodup (sub.nodup (sub.nodup (sub.nodup (sqND D.nd)))))
  · intro i m
    obtain ⟨a,u,_⟩ := info (sel.mp (sel.mp m).1).1
    have h := F.small _ _ _ a u
    apply List.mem_range.mpr
    unfold ticket
    split <;> omega
  intro i m j n e
  obtain ⟨l,p⟩ := sel.mp m
  obtain ⟨r,q⟩ := sel.mp n
  obtain ⟨mi,ai⟩ := sel.mp l
  obtain ⟨mj,aj⟩ := sel.mp r
  exact uniqueTicket F L mi mj ai aj (p.trans q.symm) e

include F in
theorem pairCharge (L : Law E A s k) (D : Data E s ps vs) (hk : 3 ≤ k) :
    (collisions s Prod.snd).length ≤ 2*(s.length*h + ps.length*ps.length*(2*b)) := by
  have a := middleBound F L hk D.nd
  have g := cost F L D
  have e := part (meets s A) (middle F)
  have u := bothWays D.nd L.ord
  omega

end Bridge.Clean.Time.Nest
