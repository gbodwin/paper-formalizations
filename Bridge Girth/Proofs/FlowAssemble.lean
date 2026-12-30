import FlowGraph
set_option autoImplicit false
namespace Bridge.Clean.Flow
open scoped Classical
open Offline Offline.Three Offline.Forest Offline.Forest.Vertex Matching
variable {V : Type} {G Y : V → V → Prop} {d : V × V} {b n p k N T K : Nat}
    {s : List Row} {D : Pad} {v : List (V × V)}

theorem contain (a : Certificate n p T K N b s D) :
    ∀ x y, extendGraph (EdgeOf s) D x y → x∈board n N ∧ y∈board n N := by
  intro x y e
  cases e with
  | old g =>
    obtain ⟨i,j⟩ := a.valid _ _ g
    exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,i,rfl⟩),
      List.mem_append_left _ (List.mem_map.mpr ⟨_,j,rfl⟩)⟩
  | new m =>
    have ⟨u,v⟩ := a.reserve.2 _ m
    exact ⟨List.mem_append_right _ (List.mem_map.mpr
      ⟨_,List.mem_range.mpr (Nat.lt_trans u v),rfl⟩),List.mem_append_right _
      (List.mem_map.mpr ⟨_,List.mem_range.mpr v,rfl⟩)⟩

theorem convert (a : Certificate n p T K N b s D) (pn : 0<N) :
    Gap n p T (4096000*(27+2*K)) := by
  refine ⟨Node6,extendGraph (EdgeOf s) D,board n N,demands N D,pay6 N,cap6 b,b,
    ?_,contain a,a.distinct,a.budget,?_,a.positive,?_,send a,?_⟩
  · simpa [board] using a.vertices
  · intro d i
    rcases List.mem_append.mp i with j|j
    · obtain ⟨c,m,rfl⟩ := List.mem_map.mp j
      have z : src c∈nodes N := List.mem_flatMap.mpr ⟨c,m,by simp⟩
      have w : dst c∈nodes N := List.mem_flatMap.mpr ⟨c,m,by simp⟩
      exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,z,rfl⟩),
        List.mem_append_left _ (List.mem_map.mpr ⟨_,w,rfl⟩),by simp [Matching.original]⟩
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp j
    exact ⟨(contain a _ _ (.new m)).1,(contain a _ _ (.new m)).2,
      fun h => Nat.ne_of_lt (a.reserve.2 _ m).1 (Sum.inr.inj h)⟩
  · rw [pricing,a.prices];omega
  intro Y g
  rw [pricing,spend]
  exact a.integral _ _ (serveCore a Y g)

theorem mainRange (hn : 40≤n) (large : 1024000*(n/20)≤M n)
    (pay : n/20≤p) (fit : p≤(n/4)^2) (range : p≤K*M n)
    (opt : Offline.Opt n p T) : Gap n p T (4096000*(27+2*K)) := by
  obtain ⟨_,_,_,c⟩ := theorem65Core hn large pay fit range opt
  exact convert c (by omega)

theorem peak (hn : 40≤n) (large : 1024000*(n/20)≤M n)
    (fit : M n≤(n/4)^2) : Gap n (M n) (M n) (4096000*(27+2*0)) := by
  obtain ⟨s,b,a,pb,r⟩ := core hn large
  obtain ⟨D,j,nd,len⟩ := padding (show n/20≤M n by omega) fit
  obtain ⟨w,e⟩ := Forest.fractional a.induced a.nd a.regular
  obtain ⟨cost,num⟩ := counts (n/20)
  apply convert (N:=n/20) (s:=s) (b:=b) (D:=D) _ (by omega)
  refine ⟨a,pb,j,nd,len,by omega,cost,fun _ _ => inside a,serve.mpr ?_,
    fun _ i => Matching.lift (w _ i),e,?_⟩
  · intro c m
    have x := a.regular c m
    have pos : 0<(select s (fun i => i.c=c)).length := Nat.lt_of_lt_of_eq pb x.symm
    obtain ⟨i,u⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
    obtain ⟨h,rfl⟩ := sel.mp u
    exact ⟨5,w _ h⟩
  intro u v ok
  have lb := Forest.integral a.induced List.nodup_range (serve.mp ok)
  rw [List.length_range] at lb
  rw [cost]
  apply Matching.ratio (show n/20≤n by omega) _ lb (C:=2048000*27)
  exact Nat.le_trans r (Nat.mul_le_mul_right _ (by decide))
end Bridge.Clean.Flow
