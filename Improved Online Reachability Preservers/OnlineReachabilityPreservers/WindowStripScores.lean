import OnlineReachabilityPreservers.WindowStripTriangles

/-! An arbitrary collection of distant terminal pairs is realized on
every main row. The predecessor score also holds throughout the prefix. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Pattern
open Layout
open scoped Classical
variable {N t d : ℕ} [NeZero d] [Nontrivial (ZMod d)] (p : Pattern N t)
local notation "Before" => SourceAudit.BeforeIn

def main (g : Copy N d) : p.Index d := .inl (.inl g)
def item (t : ℕ) (g : Copy N d) (i : Fin (N+1)) : Vertex N t d := .inl (mainAt g i)

theorem item_mem (g : Copy N d) (i : Fin (N+1)) : item t g i ∈ p.family (p.main g) :=
  (p.on_old _ _).mpr (main_mem ..)

theorem item_rank (g : Copy N d) (i : Fin (N+1)) :
    @List.idxOf _ instBEqOfDecidableEq (item t g i) (p.family (p.main g)) = i.val := by
  rw [item,main,p.place_old (main_mem ..),rows,ofFn_rank (main_injective g)]

theorem in_main {g : Copy N d} {x : Vertex N t d} (h : x ∈ p.family (p.main g)) :
    ∃ i, x = item t g i := by
  rw [main,family,rows,List.mem_map] at h
  obtain ⟨y,hy,rfl⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact ⟨i,rfl⟩

theorem compare_items (g : Copy N d) {i j : Fin (N+1)} (h : i < j) :
    Before p.family (p.main g) (item t g i) (item t g j) := p.forward (before_main g i j h)

theorem connect (g : Copy N d) (j : Fin t) (b : Bool) :
    Before p.family (.inr (p.port j b g)) (item t g (p.place j b)) (.inr (j,p.color j g)) := by
  have h := p.to_end (p.port j b g)
  rw [port_fst,port_snd] at h
  exact h

theorem arc_witness (g : Copy N d) (j : Fin t) :
    RowArcStart p.family (p.main g) (item t g (p.place j true)) (item t g (p.place j false)) := by
  have far := p.far j
  exact ⟨p.compare_items g (by omega),_,_,_,by simp [main],by simp [main],
    .inl ⟨p.connect g j false,p.connect g j true,earlier (by
      change (0:ℕ) < 1
      decide)⟩⟩

omit [NeZero d] in
private theorem position {a : Fin (N+1)} {e : p.Port d} {g : Copy N d}
    (h : item t g a = Sum.inl (p.start e)) : a = p.place e.1 e.2.1 :=
  spine_injective (congrArg Sigma.fst (Sum.inl.inj h))

theorem arc_score (distinct : Function.Injective (fun j => p.place j true))
    (g : Copy N d) (j : Fin t) :
    rowStartRank p.family (p.main g) (RowArcStart p.family (p.main g) (item t g (p.place j true))) =
      (p.place j false).val := by
  have hit := p.arc_witness g j
  rw [← p.item_rank g (p.place j false)]
  refine le_antisymm (rowStartRank_le _ hit.1.1 ?_) (le_rowStartRank _ hit.1.1 hit)
  rintro x ⟨xy,r,s,z,pr,ps,w⟩ xx
  obtain ⟨i,rfl⟩ := p.in_main xy.1
  rcases w with ⟨xz,yz,_⟩|⟨zx,zy,_⟩
  · obtain ⟨a,b,_,_,same,low,high,u,v⟩ := triangle pr ps xy xz yz
    have left := position p u
    have right := position p v
    rw [high] at right
    rw [low,same,← distinct right] at left
    subst i
    exact listBefore_ne xx rfl
  exact no_first pr ps xy zx zy

theorem early_witness (g : Copy N d) (i : Fin N) :
    RowEarlyStart p.family (p.main g) (item t g i.succ) (item t g i.castSucc) := by
  let a : Layout.Edge N := ⟨2*i.val,by omega⟩
  let b : Layout.Edge N := ⟨2*i.val+1,by omega⟩
  have left : side a false = spine i.castSucc := rfl
  have mid : side b false = side a true := rfl
  have high : side b true = spine i.succ := by apply Fin.ext; simp [b,side,spine];omega
  have u := p.forward (aux_step b g)
  have v := p.forward (aux_step a g)
  rw [mid,high] at u
  rw [left] at v
  exact ⟨p.compare_items g (show i.castSucc < i.succ from Fin.castSucc_lt_succ),_,_,_,by simp [main],by simp [main],u,v,
    earlier (by change (2:ℕ) < 3; decide)⟩

theorem early_score (g : Copy N d) (i : Fin (N+1)) (pos : 0 < i.val) :
    rowStartRank p.family (p.main g) (RowEarlyStart p.family (p.main g) (item t g i)) =
      i.val-1 := by
  let k : Fin N := ⟨i.val-1,by omega⟩
  have eq : i = k.succ := Fin.ext (by simp [k];omega)
  have hit := p.early_witness g k
  rw [← eq] at hit
  rw [show i.val-1 = k.castSucc.val from rfl,← p.item_rank g k.castSucc]
  refine le_antisymm (rowStartRank_le _ hit.1.1 ?_) (le_rowStartRank _ hit.1.1 hit)
  rintro x ⟨⟨_,_,a⟩,_⟩ ⟨_,_,b⟩
  rw [item_rank] at a b
  simp only [Fin.val_castSucc,k] at b
  omega

end OnlineReachabilityPreservers.WindowStrip.Pattern
