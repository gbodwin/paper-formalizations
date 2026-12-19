import OnlineReachabilityPreservers.WindowStripParts
import OnlineReachabilityPreservers.RankWindowBudget

/-! Read ranks from the actual row, independently of the vertex numbering. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip.Parts
open Finset RankWindows
open scoped Classical
variable {n b q L D h B : ℕ} {paths : Fin b → List (Fin n)} {P : Fin b}
variable (p : Parts (paths P) q L)

theorem orient {i : Fin q} {x y : (Fin n)} (hx : x ∈ p.lists i) (hy : y ∈ p.lists i)
    (lt : (paths P).idxOf x < (paths P).idxOf y) : SourceAudit.BeforeIn p.lists i x y := by
  have ne : x ≠ y := fun e => lt.ne (congrArg (paths P).idxOf e)
  rcases listBefore_total hx hy ne with s|s
  · exact s
  have e := listBefore_of_sublist (cut:=fun _ : (Fin b) => p.lists i) (u:=y) (v:=x) p.simple (p.sub i) s
  exact (lt.asymm e.2.2).elim

theorem forbid {starts : ((Fin b) → List (Fin n)) → (Fin b) → (Fin n) → (Fin n) → Prop}
    (sep : RowScoreSeparated paths p.lists (fun _ => P) starts)
    (f : ℕ → ℕ) (cost : ∀ x ∈ paths P, p.m ≤ (paths P).idxOf x →
        rowStartRank paths P (starts paths P x) = f ((paths P).idxOf x))
    {a b x y : Cell} (sa : a ∈ p.tail) (sb : b ∈ p.tail) (sx : x ∈ p.tail) (sy : y ∈ p.tail)
    (ab : a.2 = b.2) (xy : x.2 = y.2) (diff : a.2 ≠ x.2) (ne : a ≠ b)
    (lo : f a.1 ≤ x.1) (hi : y.1 ≤ f b.1) (lt : x.1 < y.1) : False := by
  obtain ⟨ha,ma⟩ := mem_filter.mp sa
  obtain ⟨hb,mb⟩ := mem_filter.mp sb
  obtain ⟨i,u,hu,rfl⟩ := p.member.mp ha
  obtain ⟨j,v,hv,rfl⟩ := p.member.mp hb
  obtain ⟨k,r,hr,rfl⟩ := p.member.mp (mem_filter.mp sx).1
  obtain ⟨l,s,hs,rfl⟩ := p.member.mp (mem_filter.mp sy).1
  have ij : i = j := Fin.ext ab
  have kl : k = l := Fin.ext xy
  subst j l
  have ki : k ≠ i := fun h => diff (congrArg Fin.val h.symm)
  have uv : u ≠ v := by rintro rfl;exact ne rfl
  have step := p.orient hr hs lt
  have a' := cost u ((p.sub i).subset hu) ma
  have b' := cost v ((p.sub i).subset hv) mb
  have low := a'.le.trans lo
  have high := hi.trans b'.ge
  rcases listBefore_total hu hv uv with t|t <;>
    exact sep ki rfl step t u (by simp) v (by simp) low high

theorem pack (pd : 0 < D) (size : (paths P).length = B*D)
    (room : ∀ x, p.m ≤ x → x < (paths P).length → 4^(x%h+1) ≤ x/D)
    (cost : ∀ z ∈ paths P, p.m ≤ (paths P).idxOf z →
      rowStartRank paths P (RowArcStart paths P z) = ((paths P).idxOf z/D - 4^((paths P).idxOf z%h+1))*D)
    (prev : ∀ z ∈ paths P, p.m ≤ (paths P).idxOf z →
      rowStartRank paths P (RowEarlyStart paths P z) = (paths P).idxOf z-1)
    (arc : RowScoreSeparated paths p.lists (fun _ => P) RowArcStart)
    (early : RowScoreSeparated paths p.lists (fun _ => P) RowEarlyStart) :
    Packing p.tail D h B q L := by
  have sub : p.tail ⊆ p.cells := filter_subset _ _
  refine ⟨fun _ u _ v => p.unique (sub u) (sub v),fun _ u => p.label (sub u),?_,
    fun _ u => room _ (mem_filter.mp u).2 (p.fit (sub u)),p.cap,?_,?_⟩
  · intro a ha
    have lt := p.fit (sub ha)
    rw [size] at lt
    exact (Nat.div_lt_iff_lt_mul pd).mpr lt
  · intro a ha b hb x hx y hy ab xy diff lo lt hi
    apply p.forbid early (fun z => z-1) _ ha hb hx hy ab xy diff
      (by rintro rfl;omega) (by omega) (by omega) lt
    exact prev
  intro a ha b hb x hx y hy ab xy diff ne lo hi lt
  have small : start D h a * D ≤ x.1 :=
    (Nat.mul_le_mul_right D lo).trans (by
      rw [mul_comm]
      exact Nat.mul_div_le ..)
  have big : y.1 < start D h b * D := (Nat.div_lt_iff_lt_mul pd).mp hi
  apply p.forbid arc (fun z => (z/D - 4^(z%h+1))*D) _ ha hb hx hy ab xy diff ne small big.le lt
  exact cost

end OnlineReachabilityPreservers.WindowStrip.Parts
