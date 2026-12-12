import OnlineReachabilityPreservers.CascadeRiver

/-! Two disjoint repetitions could only meet at the middle vertex.
That would give a triangle on three original paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade.Quiet
open Detour OnlineReachabilityPreservers.Span Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r k W : ℕ} {rows : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)}
variable (h : Quiet rows W k r T) (w : Trace rows W k (r+1) T)
include h

theorem overlap {a b i j : ℕ} (ab : a < b) (bi : b < i) (ij : i < j) (jl : j < w.l)
    (first : w.r a = w.r b) (last : w.r i = w.r j) : False := by
  have bl := bi.trans (ij.trans jl)
  have l := w.small.trans h.high
  have left := h.spacing w ab bl first
  have right := h.spacing w ij jl last
  have az : a = 0 := by omega
  have mid : b+1 = i := by omega
  have endpt : j+1 = w.l := by omega
  subst a
  have xy := (w.step b bl).2.1
  have yz := (w.step j jl).2.1
  rw [← first,mid] at xy
  rw [← last,endpt] at yz
  have ay : w.v 0 ≠ w.v i := by
    intro e
    apply w.apart 0 b ab bl first
    have m := w.same b bl
    rw [← first,mid] at m
    rw [e,← m]
  have by' : w.v i ≠ w.v w.l := by
    intro e
    apply w.apart i j ij jl last
    have m := w.same j jl
    rw [← last,endpt] at m
    rw [e,← m]
  have diff : w.r 0 ≠ w.r i :=
    first.trans_ne (by rw [← mid]; exact w.neighbors (by omega))
  have ar := h.off w 0 (by omega)
  have br := h.off w i (by omega)
  have use := (w.step i (by omega)).1
  rcases listBefore_total (paths := rows) (w.step 0 (by omega)).1 xy ay with e|e
  · exact by' (h.toBase.fork diff br.symm e w.river use yz)
  exact h.toBase.miss ar e w.river diff.symm br use yz

theorem widest :
    ∃ a b, a < b ∧ b < w.l ∧ w.r a = w.r b ∧
      (w.labels (b+1) w.l ++ w.labels 0 a).Nodup ∧
      w.r a ∉ w.labels (b+1) w.l ++ w.labels 0 a := by
  classical
  let S := (range w.l).filter w.Pair
  obtain ⟨d,pair⟩ := h.exists_pair w
  have nonempty : S.Nonempty := by
    obtain ⟨i,j,ij,jl,e,l⟩ := pair
    exact ⟨d,mem_filter.mpr ⟨mem_range.mpr (by omega),i,j,ij,jl,e,l⟩⟩
  obtain ⟨a,b,ab,bl,eq,len⟩ := (mem_filter.mp (S.max'_mem nonempty)).2
  have max {i j} (ij : i < j) (jl : j < w.l) (e : w.r i = w.r j) :
      j-(i+1) ≤ b-(a+1) := by
    rw [len]
    exact S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega),i,j,ij,jl,e,rfl⟩)
  have right : (w.labels (b+1) w.l).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|same|lt
    · exact (h.overlap w ab (by omega) (by omega) (by omega) eq e).elim
    · exact same
    exact (h.overlap w ab (by omega) (by omega) (by omega) eq e.symm).elim
  have left : (w.labels 0 a).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|same|lt
    · exact (h.overlap w (by omega) (by omega) ab bl e eq).elim
    · exact same
    exact (h.overlap w (by omega) (by omega) ab bl e.symm eq).elim
  refine ⟨a,b,ab,bl,eq,List.nodup_append.mpr
    ⟨right,left,?_⟩,?_⟩
  · intro x hx y hy same
    subst y
    obtain ⟨i,bi,il,ei⟩ := w.mem_labels hx
    obtain ⟨j,_,ja,ej⟩ := w.mem_labels hy
    have := max (by omega) il (ej.trans ei.symm)
    omega
  intro hit
  rcases List.mem_append.mp hit with right|left
  · obtain ⟨i,bi,il,e⟩ := w.mem_labels right
    have := max (by omega) il e.symm
    omega
  obtain ⟨j,_,ja,e⟩ := w.mem_labels left
  have := max (by omega) bl (e.trans eq)
  omega

end OnlineReachabilityPreservers.Cascade.Quiet
