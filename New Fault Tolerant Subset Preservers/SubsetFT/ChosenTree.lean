import SubsetFT.PaperBlock
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

open Select Review
variable {G : Rel n} {p : Fin n → Fin n} {s t x : Fin n} {a b : A} {h : A → Nat}
variable {w : Cost n A}

omit [Scale A] in
theorem uniqueLength (r : Hops w h) (u : Walk (tree G p) w s t a)
    (v : Walk (tree G p) w s t b) (eq : h a = h b) : a = b := by
  induction u generalizing b with
  | nil =>
    cases v with
    | nil => rfl
    | step =>
      rw [r.zero,r.add,r.one] at eq
      omega
  | step _ e ih =>
    cases v with
    | nil => rw [r.zero,r.add,r.one] at eq;omega
    | step v f =>
      obtain rfl := e.2.symm.trans f.2
      rw [r.add,r.add,r.one] at eq
      rw [ih v (by omega)]

theorem projectedTree (r : Hops F.w h) : Out F.G (tree F.G F.p) (unit n) F.s := by
  refine ⟨F.out.1,?_⟩
  intro v d best
  obtain ⟨_,q,_⟩ := r.lift best.1
  obtain ⟨_,k⟩ := shortest F.pos q
  rw [best.unique (r.opt k)]
  exact r.lower (F.out.2 k)

theorem sameTree (r : Hops F.w h) :
    F.anc x t ↔ Below F.G (unit n) F.s F.p x t := by
  constructor
  · rintro ⟨a,b,l,q,d⟩
    exact ⟨_,_,r.opt l,r.lower q,by rw [← r.add];exact r.opt d⟩
  rintro ⟨a,b,l,q,d⟩
  obtain ⟨_,u,_⟩ := r.lift l.1
  obtain ⟨_,k⟩ := shortest F.pos u
  obtain ⟨_,v,eq⟩ := r.lift q
  have z := (F.out.2 k).append v
  obtain ⟨_,e⟩ := shortest F.pos (z.mono F.out.1)
  have g := uniqueLength r z (F.out.2 e) (by rw [r.add,eq,(r.opt k).unique l,(r.opt e).unique d])
  exact ⟨_,_,k,v,by rw [g];exact e⟩

/-- Every unit digraph admits the fixed tree, selector, and exact
H₀ table used by the block theorem. No reachability premise. -/
theorem instantiate (G : Rel n) (s : Fin n) (S : Hit.V n) :
    ∃ (A : Type) (_ : Zero A) (_ : Add A) (_ : LE A) (_ : Scale A)
      (F : Plan n A) (h : A → Nat) (B : Table n),
      F.G = G ∧ F.s = s ∧ Unique F.G F.w ∧ Hops F.w h ∧
      (∀ J, Sub J F.G → Consistent (Pick J F.w)) ∧
      Out G (tree G F.p) (unit n) s ∧ (∀ x t, F.anc x t ↔ Below G (unit n) s F.p x t) ∧
      Correct F h S B ∧ F.H.length ≤ n+n*S.length*2 := by
  obtain ⟨A,z,ad,le,sc,w,h,pos,r,sep⟩ := tags G (cross (List.finRange n) (List.finRange n))
  have un := isolate pos sep
  obtain ⟨p,out⟩ := makeTree pos s
  let base : Plan n A := ⟨G,w,s,p,(List.finRange n).map (fun v => (p v,v)),pos,out,by
    rintro _ v ⟨_,rfl⟩
    exact List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩⟩
  obtain ⟨D,ct,B,ok⟩ := buildTable base h S
  let F := {base with H := D, ct := ct}
  exact ⟨A,z,ad,le,sc,F,h,B,rfl,rfl,un,r,fun _ => consistent un,projectedTree (F := F) r,
    fun _ _ => sameTree (F := F) r,ok,initialSize ok⟩
end SubsetFT.Costs
