import OnlineReachabilityPreservers.EightNested

/-! A separation test for full cutoff eight after triangle removal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V]

/-- The enclosing intervals prevent nesting. The landing scores handle
the repeated arc, including returns sharing a leg with an outside walk. -/
theorem EightRanked.split {rows : I → List V} {f : I → V → ℕ} (ranked : EightRanked rows f)
    (ss : ∀ i, (rows i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    {J : Type*} {pieces retained : J → List V} {parent : J → I}
    (intervals : DisjointContiguousPieces rows pieces parent)
    (sub : ∀ j, (retained j).Sublist (pieces j))
    (sep : ∀ ⦃i j : J⦄ ⦃u x y v⦄, i ≠ j → parent i = parent j →
      Before retained i u x → Before retained j y v →
      f (parent i) x ≤ (rows (parent i)).idxOf y →
      (rows (parent i)).idxOf v ≤ f (parent i) u → False) :
    BridgeFree (Before retained) 8 := by
  have projected {j x y} (step : Before retained j x y) : Before rows (parent j) x y :=
    intervals.project ss (listBefore_of_sublist (intervals.simple_of_simple_source ss j) (sub j) step)
  have apart : ∀ ⦃i j x⦄, i ≠ j → parent i = parent j → x ∈ retained i → x ∈ retained j → False :=
    fun i j _ ne eq hx hy => intervals.2 ne eq ((sub i).subset hx) ((sub j).subset hy)
  refine ranked.split_unless_nested (@unique) safe free (@projected) (@apart) ?_ (@sep)
  rintro ⟨i,j,s,t,u,v,ne,eq,st,uv,us,tv,_,_⟩
  have sv := (projected st).2.2.trans tv.2.2
  obtain ⟨lo,hi,e⟩ := intervals.1 j
  rw [← eq] at e
  have hu := (sub j).subset uv.1
  have hv := (sub j).subset uv.2.1
  rw [e] at hu hv
  apply intervals.2 ne eq ((sub i).subset st.1)
  rw [e]
  exact mem_listIndexInterval.mpr ⟨us.2.1,(mem_listIndexInterval.mp hu).2.1.trans us.2.2.le,
    sv.le.trans (mem_listIndexInterval.mp hv).2.2⟩

end OnlineReachabilityPreservers
