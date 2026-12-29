import SubsetFT.OneEnd
namespace SubsetFT.Suffix
open Std Scale Select Review Uniform Rect
variable {n : Nat} {s t : Fin n} {G H : Rel n} {l S T : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A} {dir : Bool}

theorem turn {a : A} (r : route G w t s l a) :
    ∃ k, (s::l).reverse = t::k ∧ route (rev G) (rev w) s t k a := by
  induction l generalizing s a with
  | nil =>
    obtain ⟨rfl,rfl⟩ := r
    exact ⟨[],rfl,rfl,rfl⟩
  | cons u l ih =>
    obtain ⟨e,b,p,rfl⟩ := r
    obtain ⟨k,g,q⟩ := ih p
    have h : route (rev G) (rev w) s u [s] (w s u) :=
      ⟨e,0,⟨rfl,rfl⟩,(add_zero _).symm⟩
    exact ⟨k ++ [s],by rw [List.reverse_cons,g,List.cons_append],by rw [comm];exact Select.join q h⟩

theorem flipUnique (un : Unique G w) : Unique (rev G) (rev w) := by
  intro H sub s t l k a best r p
  obtain ⟨i,g,q⟩ := turn r
  obtain ⟨j,e,h⟩ := turn p
  have same := un (H:=rev H) (fun _ _ d => sub d) best.flip q h
  rw [same] at g
  exact (List.cons.inj (List.reverse_inj.mp (g.trans e.symm))).2

theorem flipProject (pr : projects G (unit n) w) :
    projects (rev G) (unit n) (rev w) := by
  intro H sub s t l a r best
  obtain ⟨i,g,q⟩ := turn r
  obtain ⟨b,d,m⟩ := pr (H:=rev H) (fun _ _ e => sub e) q best.flip
  obtain ⟨j,u,p⟩ := turn d
  rw [← g,List.reverse_reverse] at u
  obtain rfl := (List.cons.inj u).2
  exact ⟨_,p,m.flip⟩

omit [Zero A] [Add A] [LE A] [Scale A] in
theorem flipRegime (mode : Regime dir G w) : Regime dir (rev G) (rev w) := by
  constructor
  · rintro e i j h ⟨d,r⟩
    exact mode.1 e h ⟨d,r.flip⟩
  intro e
  obtain ⟨simple,sy,eq⟩ := mode.2 e
  exact ⟨simple,fun _ _ h => sy h,fun i j => eq j i⟩

theorem flipUsed (e : Used G w S T s t) : Used (rev G) (rev w) T S t s := by
  obtain ⟨u,v,f,l,a,b,h,⟨_,r,m⟩,i,j,eq⟩ := e
  have cutEq : cut (rev G) f = rev (cut G f) := by
    funext x y
    apply propext
    cases f with
    | ok => exact Iff.rfl
    | vertex z => simp only [cut,rev,live];exact and_congr_right (fun _ => and_comm)
    | edge | pair => simp [single] at h
  obtain ⟨k,p,q⟩ := turn r
  refine ⟨v,u,f,k,b,a,h,by rw [cutEq];exact ⟨_,q,m.flip⟩,j.reverse,i.reverse,?_⟩
  rw [← p,eq];simp

end SubsetFT.Suffix
