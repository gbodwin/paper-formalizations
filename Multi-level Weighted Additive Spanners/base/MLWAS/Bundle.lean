import MLWAS.RealSubset
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

theorem through {e : Sym2 V} (r : Walk G K x y d) :
    Walk G (K.erase e) x y d ∨ ∃ z ∈ e, ∃ i j, Walk G K x z i ∧ Walk G K z y j ∧ i+j=d := by
  induction r with
  | nil => exact Or.inl (.nil _)
  | @cons u v y t edge r ih =>
    by_cases eq : s(u,v) = e
    · subst e; exact Or.inr ⟨u,by simp,_,_,.nil _,.cons edge r,by ring⟩
    rcases ih with a|⟨z,h,i,j,r,q,l⟩
    · exact Or.inl (.cons (mem_erase.mpr ⟨eq,edge⟩) a)
    exact Or.inr ⟨z,h,_,_,.cons edge r,q,by linarith⟩

variable [Fintype V]
abbrev OptionId (V : Type) := Sym2 V × ℕ
def options (H : Edges V) (G : Graph V) := H ×ˢ range (levels G)
def bundle (G : Graph V) (S : Finset V) (p : OptionId V) :=
  attachAll G ∅ (active G S) (Cube.ends p.1) (scale p.2)

def demand (G : Graph V) (S : Finset V) :=
  (Cube.trips G).filter fun D => D.x ∈ S ∧ D.y ∈ S ∧ D.x ≠ D.y

def serves (S : Finset V) (p : OptionId V) (D : Trip G) :=
  Within G (bundle G S p) D.x D.y (limit D)

theorem attachment (r : Walk G K x z i) (sub : K ⊆ G.E)
    (p : OptionId V) (h : K.card ≤ 2*scale p.2) (a : x ∈ active G S) (u : z ∈ p.1) :
    Within G (bundle G S p) x z i := by
  have live : Within G G.E x z i := ⟨_,le_rfl,r.mono sub⟩
  refine route (empty_subset _) (empty_subset _) (Subset.rfl (s := bundle G S p))
    a (mem_filter.mpr ⟨mem_univ _,u⟩) live ?_
  exact ((patch_best ∅ live).2.2 K sub ⟨_,le_rfl,r.mono subset_union_right⟩).trans h

theorem options_for (ok : Spans G K (2*G.W) S) (m : D ∈ demand G S) :
    ∃ W ⊆ K, ∃ j < levels G, scale j ≤ W.card ∧ ∀ e ∈ W, serves S (e,j) D := by
  obtain ⟨_,hx,hy,ne⟩ := mem_filter.mp m
  have a : D.x ∈ active G S := mem_filter.mpr ⟨hx,_,hy,Ne.symm ne,_,D.path⟩
  have b : D.y ∈ active G S := mem_filter.mpr ⟨hy,_,hx,ne,_,D.path.rev⟩
  obtain ⟨_,r,le⟩ := ok.2 _ hx _ hy _ D.path
  let T := K.powerset.filter fun J => Within G J D.x D.y (limit D)
  obtain ⟨W,w,small⟩ := exists_min_image T Finset.card
    ⟨K,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,_,le,r⟩⟩
  obtain ⟨sub,d,t,q⟩ := mem_filter.mp w
  have h := mem_powerset.mp sub
  have u := h.trans ok.1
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
  exact ⟨_,by linarith,c.append p.rev⟩

theorem bundle_card (G : Graph V) (S : Finset V) (p : OptionId V) :
    (bundle G S p).card ≤ 4*(active G S).card*scale p.2 := by
  apply attach_card.trans
  convert Nat.mul_le_mul_right ((active G S).card*(2*scale p.2)) (Cube.two p.1) using 1 <;> ring

end
end MLWAS.Continuous.Pack

