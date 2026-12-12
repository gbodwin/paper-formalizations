import OnlineReachabilityPreservers.FountainCount
import OnlineReachabilityPreservers.RavelMatching

/-! On the long path only the common hub can be the landing
of one return and the source of another. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fountain
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {m q L : ℕ} (f : Fin q → List (Fin q))
variable {j : Fin (count m q)} {a b : Fin (size m q)}

private theorem off_main (ne : name q P ≠ j) (h : Before (family m f) j a b)
    {z : V m} (meet : a = point q z ∨ b = point q z) :
    ∃ i d, a = point q (tail i d) ∧ b = point q (tip i d) := by
  obtain ⟨c,rfl⟩ := (numbering m q).surjective j
  rcases c with (⟨i,d⟩|u)|v
  · change Before (family m f) (name q (leg i d)) a b at h
    unfold SourceAudit.BeforeIn at h
    rw [original] at h
    have diff := (point_inj m q).ne (different i d)
    refine ⟨i,d,?_⟩
    simp only [leg,rows,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
    obtain ⟨rfl|rfl,rfl|rfl,lt⟩ := h <;> simp_all
  · exact (ne (congrArg (numbering m q) (congrArg Sum.inl
      (congrArg Sum.inr (Subsingleton.elim 0 u))))).elim
  have mem : point q z ∈ family m f (numbering m q (.inr v)) := by
    rcases meet with rfl|rfl
    · exact h.1
    exact h.2.1
  simp [family,point,sumListRows,List.map_map,Function.comp_def] at mem

private theorem center {z : Fin (2*m+4)} {i j : Fin m} {c d : Fin 8}
    (incoming : Sum.inl z = tip i c) (outgoing : Sum.inl z = tail j d) : z = y := by
  have low : 2 ≤ z.val ∧ z.val ≤ m+3 := by
    fin_cases c <;> simp [tip] at incoming <;> subst z <;> simp [t,w,y]; omega
  fin_cases d <;> simp [tail] at outgoing <;> subst z <;> simp [x,y,v] at *

theorem hub {x y' t : Fin (size m q)}
    (link : Ravel.Via (family m f) (name q P) x y' t) :
    y' = point q (.inl y) := by
  obtain ⟨_,_,_,_,⟨on,A,B,r,_,pb,_,ry⟩,_,_,_,C,E,s,pc,_,ys,_⟩ := link
  have mem := on.1
  rw [original] at mem
  simp only [P,rows,List.mem_map] at mem
  obtain ⟨_,⟨z,_,rfl⟩,rfl⟩ := mem
  obtain ⟨i,c,_,ic⟩ := off_main f pb ry (.inr rfl)
  obtain ⟨j,d,jd,_⟩ := off_main f pc ys (.inl rfl)
  rw [center (point_inj m q ic) (point_inj m q jd)]

theorem shared (x : Fin (size m q)) :
    Ravel.width (family m f) L (name q P) x ≤ 1 := by
  have h := Ravel.cover (rows := family m f) (L := L) (i := name q P) (x := x)
    {point q (.inl y)} ∅ fun _ _ link => .inl (mem_singleton.mpr (hub f link))
  simpa using h

end OnlineReachabilityPreservers.Fountain
