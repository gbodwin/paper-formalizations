import Corner
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {X P V : Type} {s : Rows P V} {E : Edge P V} {t : List X}
  {f g h : X → P} {w : X → V} {ps : List P} {r : Nat}

noncomputable def faces (E : Edge P V) (t : List X) (w : X → V)
    (f g h : X → P) (c : P) (ps : List P) :=
  select (square ps) (fun z => turn E t w f g h c z.1 z.2)

/-- Distinguish the two possible directions at a common neighbor. -/
theorem pairs (D : Board s t w f g h) (d : Plane E s) (nd : ps.Nodup) (c : P) :
    (collisions (faces E t w f g h c ps) Prod.snd).length ≤ 2*(ps.length*ps.length) := by
  classical
  let S := faces E t w f g h c ps
  let code := fun z : (P × P) × (P × P) =>
    ((z.1.1,z.2.1),decide (corner E t w f g h c z.1.1 z.2.1 z.1.2))
  let target := (square ps).map (fun u => (u,true)) ++ (square ps).map (fun u => (u,false))
  have size : target.length = 2*(ps.length*ps.length) := by simp [target,sqLength,Nat.two_mul]
  have nds : S.Nodup := sub.nodup (sqND nd)
  rw [← size]
  apply cardMap (f := code) (sub.nodup (sqND nds))
  · intro z hz
    obtain ⟨l,m⟩ := inSquare.mp (sel.mp hz).1
    have eq := inSquare.mpr (And.intro (inSquare.mp (sel.mp l).1).1
      (inSquare.mp (sel.mp m).1).1)
    apply List.mem_append.mpr
    unfold code
    cases decide (corner E t w f g h c z.1.1 z.2.1 z.1.2) with
    | false => exact .inr (List.mem_map.mpr ⟨_,eq,rfl⟩)
    | true => exact .inl (List.mem_map.mpr ⟨_,eq,rfl⟩)
  rintro ⟨⟨a,b⟩,⟨j,x⟩⟩ hx ⟨⟨u,y⟩,⟨v,z⟩⟩ hy eq
  obtain ⟨m,bx,ne⟩ := sel.mp hx
  obtain ⟨n,yz,_⟩ := sel.mp hy
  change b=x at bx
  change y=z at yz
  obtain ⟨l,e⟩ := Prod.mk.inj eq
  obtain ⟨a',j'⟩ := Prod.mk.inj l
  change a=u at a'
  change j=v at j'
  subst u; subst v; subst x; subst z
  have aj : a ≠ j := by intro h; subst j; exact ne rfl
  obtain ⟨l₁,r₁⟩ := inSquare.mp m
  obtain ⟨l₂,r₂⟩ := inSquare.mp n
  have A : turn E t w f g h c a b := (sel.mp l₁).2
  have B : turn E t w f g h c j b := (sel.mp r₁).2
  have C : turn E t w f g h c a y := (sel.mp l₂).2
  have F : turn E t w f g h c j y := (sel.mp r₂).2
  have iff : corner E t w f g h c a j b ↔ corner E t w f g h c a j y := by simpa using e
  have byeq : b=y := by
    by_cases g' : corner E t w f g h c a j b
    · exact oneCorner D d aj (A.left D) g' (iff.mp g')
    exact oneCorner D d (Ne.symm aj) (B.left D) ((orient D d aj A B).resolve_left g')
      ((orient D d aj C F).resolve_left (fun u => g' (iff.mpr u)))
  subst y; rfl

theorem faceBound (D : Board s t w f g h) (d : Plane E s) (nd : ps.Nodup)
    (lo : 4 ≤ r) (hi : 16*ps.length ≤ r*r) (c : P) :
    (faces E t w f g h c ps).length ≤ r*ps.length := by
  have nds : (faces E t w f g h c ps).Nodup := sub.nodup (sqND nd)
  rcases (collisionBudget nds (f := Prod.snd) (l := ps)
    (fun _ m => (inSquare.mp (sel.mp m).1).2) _ (pairs D d nd c)).2 with a|a
  · exact Nat.le_trans a (Nat.mul_le_mul_right _ lo)
  apply Nat.mul_self_le_mul_self_iff.mp
  apply Nat.le_trans a
  rw [Nat.mul_mul_mul_comm r ps.length]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hi)
  exact Nat.le_of_eq (by rw [show 16=8*2 by rfl]; ac_rfl)
end Bridge.Clean.Fan
