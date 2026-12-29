import MLWAS.ProfileFive
namespace MLWAS.Continuous.Cut
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S Z : Finset V} {D : Trip G} {T : Finset (Trip G)}

def keep (K : Edges V) (Z : Finset V) :=
  K.filter fun e => ∀ z ∈ Z, z ∉ e

def localSet (G : Graph V) (S : Finset V) (H : Edges V) (e : Sym2 V) :=
  S.filter fun x => ∃ v ∈ e, ∃ d, Walk G H x v d

def hit (z : V) (D : Trip G) := Within G (tree G z) D.x D.y (limit D)

theorem dichotomy (r : Walk G K x y d) (Z : Finset V) :
    Walk G (keep K Z) x y d ∨
    ∃ z ∈ Z, ∃ i j, Walk G K x z i ∧ Walk G K z y j ∧ i+j = d := by
  induction r with
  | nil => exact Or.inl (.nil _)
  | @cons u v y l a r ih =>
    by_cases h : u ∈ Z
    · exact Or.inr ⟨_,h,_,_,.nil _,.cons a r,zero_add _⟩
    by_cases f : v ∈ Z
    · exact Or.inr ⟨_,f,_,_,.edge a,r,rfl⟩
    rcases ih with t|⟨z,hz,i,j,p,q,m⟩
    · refine Or.inl (.cons (mem_filter.mpr ⟨a,?_⟩) t)
      intro z hz e
      simp at e
      rcases e with rfl|rfl <;> contradiction
    exact Or.inr ⟨_,hz,_,_,.cons a p,q,by linarith⟩

theorem residual (sub : K ⊆ G.E) (r : Within G K D.x D.y (limit D)) (Z : Finset V) :
    (∃ z ∈ Z, hit z D) ∨ Within G (keep K Z) D.x D.y (limit D) := by
  obtain ⟨d,b,p⟩ := r
  rcases dichotomy p Z with q|⟨z,hz,i,j,u,v,h⟩
  · exact Or.inr ⟨_,b,q⟩
  obtain ⟨_,le,f⟩ := tree_path (u.rev.mono sub)
  obtain ⟨_,lt,g⟩ := tree_path (v.mono sub)
  exact Or.inl ⟨_,hz,_,by linarith,f.append g.rev⟩

def joins (p : OptionId V) (D : Trip G) := serves {D.x,D.y} p D

theorem local_options (sub : H ⊆ G.E) (m : D ∈ demand G S)
    (r : Within G H D.x D.y (limit D)) :
    ∃ W ⊆ H, ∃ j < levels G, scale j ≤ W.card ∧ ∀ e ∈ W,
      D.x ∈ localSet G S H e ∧ D.y ∈ localSet G S H e ∧ joins (e,j) D := by
  obtain ⟨_,hx,hy,ne⟩ := mem_filter.mp m
  have a : D.x ∈ active G {D.x,D.y} :=
    mem_filter.mpr ⟨by simp,D.y,by simp,Ne.symm ne,_,D.path⟩
  have b : D.y ∈ active G {D.x,D.y} :=
    mem_filter.mpr ⟨by simp,D.x,by simp,ne,_,D.path.rev⟩
  let T := H.powerset.filter fun J => Within G J D.x D.y (limit D)
  obtain ⟨W,w,small⟩ := exists_min_image T Finset.card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,r⟩⟩
  obtain ⟨u,d,t,q⟩ := mem_filter.mp w
  have h := mem_powerset.mp u
  have u := h.trans sub
  have pos : 0 < W.card := by
    have z : ∀ x y t, Walk G W x y t → x ≠ y → 0 < W.card := by
      intro x y t f n
      cases f with
      | nil => contradiction
      | cons e _ => exact card_pos.mpr ⟨_,e⟩
    exact z _ _ _ q ne
  let j := Nat.log 2 W.card
  have lt : j < levels G := Nat.lt_succ_of_le (Nat.log_mono_right (show W.card ≤ 2*G.E.card+1
    from (card_le_card u).trans (by omega)))
  have bound : W.card ≤ 2*scale j :=
    (show W.card < 2*scale j by simpa [scale,j,pow_succ'] using Nat.lt_pow_succ_log_self (show 1 < 2 by decide) W.card).le
  refine ⟨W,h,j,lt,Nat.pow_log_le_self _ pos.ne',?_⟩
  intro e he
  rcases through (e:=e) q with v|⟨z,hz,i,l,left,right,eq⟩
  · have bad := small (W.erase e) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans h),_,t,v⟩)
    rw [card_erase_of_mem he] at bad
    omega
  obtain ⟨_,f,c⟩ := attachment left u (e,j) bound a hz
  obtain ⟨_,g,p⟩ := attachment right.rev u (e,j) bound b hz
  exact ⟨mem_filter.mpr ⟨hx,z,hz,_,left.mono h⟩,mem_filter.mpr ⟨hy,z,hz,_,right.rev.mono h⟩,
    _,by linarith,c.append p.rev⟩

end
end MLWAS.Continuous.Cut

