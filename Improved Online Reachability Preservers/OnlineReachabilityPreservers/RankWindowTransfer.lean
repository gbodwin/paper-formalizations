import OnlineReachabilityPreservers.RankWindowPieces
import OnlineReachabilityPreservers.RankWindowScores

/-! Transfer the two exact separation predicates to the finite count. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows.Plan
open Finset
open scoped Classical
variable {g : Plan} {q L D h B : ℕ}

theorem suffix {x : g.V} (lo : g.m ≤ x.val) (hi : x.val < g.N) :
    ∃ j : Fin g.t, x.val = g.m+j.val := by
  unfold N at hi
  exact ⟨⟨x.val-g.m,by omega⟩,show x.val = g.m+(x.val-g.m) by omega⟩

namespace Parts
variable (p : Parts g q L)

theorem orient {i : Fin q} {x y : g.V} (hx : x ∈ p.lists i) (hy : y ∈ p.lists i)
    (lt : x.val < y.val) : SourceAudit.BeforeIn p.lists i x y := by
  have ne : x ≠ y := fun e => lt.ne (congrArg Fin.val e)
  rcases listBefore_total hx hy ne with s|s
  · exact s
  have e := listBefore_of_sublist (cut:=fun _ : g.I => p.lists i) (u:=y) (v:=x) (g.simple g.main) (p.sub i) s
  exact (lt.asymm (main_step.mp e).1).elim

theorem forbid {starts : (g.I → List g.V) → g.I → g.V → g.V → Prop}
    (sep : RowScoreSeparated g.rows p.lists (fun _ => g.main) starts)
    (f : ℕ → ℕ) (cost : ∀ x : g.V, g.m ≤ x.val → x.val < g.N →
        rowStartRank g.rows g.main (starts g.rows g.main x) = f x.val)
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
  have a' := cost u ma ((g.on_spine u).mp ((p.sub i).subset hu))
  have b' := cost v mb ((g.on_spine v).mp ((p.sub i).subset hv))
  have low := a'.le.trans (lo.trans (g.rank ((p.sub k).subset hr)).ge)
  have high := (g.rank ((p.sub k).subset hs)).le.trans (hi.trans b'.ge)
  rcases listBefore_total hu hv uv with t|t <;>
    exact sep ki rfl step t u (by simp) v (by simp) low high

theorem pack (pd : 0 < D) (size : g.N = B*D)
    (room : ∀ x, g.m ≤ x → x < g.N → 4^(x%h+1) ≤ x/D)
    (cost : ∀ j, g.a j = ((g.m+j.val)/D - 4^((g.m+j.val)%h+1))*D)
    (arc : RowScoreSeparated g.rows p.lists (fun _ => g.main) RowArcStart)
    (early : RowScoreSeparated g.rows p.lists (fun _ => g.main) RowEarlyStart) :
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
    intro z m n
    obtain ⟨j,e⟩ := suffix m n
    exact early_score e
  intro a ha b hb x hx y hy ab xy diff ne lo hi lt
  have small : start D h a * D ≤ x.1 :=
    (Nat.mul_le_mul_right D lo).trans (by
      rw [mul_comm]
      exact Nat.mul_div_le ..)
  have big : y.1 < start D h b * D := (Nat.div_lt_iff_lt_mul pd).mp hi
  apply p.forbid arc (fun z => (z/D - 4^(z%h+1))*D) _ ha hb hx hy ab xy diff ne small big.le lt
  intro z m n
  obtain ⟨j,e⟩ := suffix m n
  rw [arc_score e,cost,e]

end Parts
end OnlineReachabilityPreservers.RankWindows.Plan
