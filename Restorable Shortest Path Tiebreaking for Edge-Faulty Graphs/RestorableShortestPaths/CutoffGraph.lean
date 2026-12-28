import RestorableShortestPaths.CutoffStage
import RestorableShortestPaths.DualOrder

/-! Realization of the cutoff problem on a fixed baseline path. -/
namespace RestorableShortestPaths.Cutoff
open InternalFaults
variable {V : Type*} {G H : Graph V} {s t u v x y : V} {e f : Arc V}
  {p q a b r : Route V} {h i j : Nat} {A : Finset V} {B : V → Prop}

def onPath (G : Graph V) (s t : V) (p : Route V) : Frame V where
  J := trimmed G (fun z => z ∈ vertices t p)
  t := t
  entry k z := z ≠ t ∧ ∃ l r, p=l++r ∧ Walk G s z l ∧ Walk G z t r ∧ l.length=k
  proper := fun _ _ h => h.1

theorem lower_on (hp : Shortest G s t p) (fit : Fits (onPath G s t p) i h q) :
    p.length ≤ h := by
  obtain ⟨k,_,z,⟨_,l,r,_,wl,_,rfl⟩,w,len⟩ := fit
  have hb : Walk G z t q := w.mono (fun h => h.1)
  simpa using (hp.min _ (wl.append hb)).trans (by simpa using len : (l++q).length ≤ h)

theorem outside (hw : Walk G s t p) (hf : ¬ (f.1 ∈ vertices t p ∧ f.2 ∈ vertices t p)) :
    Avoids p f :=
  ⟨fun h => hf (hw.arc_ends h),fun h => hf (hw.arc_ends h).symm⟩

theorem realize (hp : Shortest G s t p) (eq : p=a++e::b)
    (hf : ¬ (f.1 ∈ vertices t p ∧ f.2 ∈ vertices t p))
    (saved : Saved (onPath G s t p) A a.length h f) :
    ∃ r, Walk (G.without [e,f]) s t r ∧ r.length ≤ h ∧ ∃ y ∈ A, Ends r y t := by
  obtain ⟨q,⟨k,hk,z,⟨_,l,r,hl,wl,_,rfl⟩,w,len⟩,av,y,hy,he⟩ := saved
  have free := outside hp.walk hf
  rw [hl,avoids_append] at free
  have mem : e ∈ p := eq ▸ List.mem_append_right _ List.mem_cons_self
  have insideE : inside (fun z => z ∈ vertices t p) [e] := by
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact hp.walk.arc_ends mem
  have wq : Walk (G.without [e]) z t q := w.mono (sub insideE)
  have avl : Avoids l e := by
    rw [eq] at hp
    obtain ⟨u,v⟩ := e
    obtain ⟨hu,_,_,hv,_⟩ := hp.slot
    exact wl.avoid_before hu hv hk (by simp;omega)
  rw [pair_comm]
  exact ⟨l++q,((wl.delete avl).append wq).delete (avoids_append.mpr ⟨free.1,av⟩),
    by simpa using len,y,hy,append_last _ he⟩

theorem after_cutoff (hp : Shortest G s t (a++e::b)) (w : Walk G u t q)
    (hl : q.length ≤ b.length) : Avoids q e := by
  obtain ⟨u',v⟩ := e
  obtain ⟨_,_,hv,_,hu⟩ := hp.slot
  apply avoids_rev.mp
  exact w.reverse.avoid_before hu.reverse hv.reverse (by simp; omega) (by simpa)

theorem exit (subG : Subgraph H G) (hs : B s) (hx : ¬ B x)
    (w : Walk H s t p) (last : Ends p x t) :
    ∃ z l r, p=l++r ∧ Walk H s z l ∧ Walk H z t r ∧ B z ∧
      Walk (trimmed G B) z t r ∧ Ends r x t := by
  induction hn : p.length using Nat.strong_induction_on generalizing s p with
  | h n ih =>
  by_cases ok : ∀ e ∈ p, ¬ (B e.1 ∧ B e.2)
  · exact ⟨s,[],p,rfl,.nil _,w,hs,w.transfer (fun e hm => ⟨subG (w.mem_adj hm),ok e hm⟩),last⟩
  push Not at ok
  obtain ⟨⟨u,v⟩,hm,hu,hv⟩ := ok
  obtain ⟨l,r,rfl,wl,adj,wr⟩ := w.cutArc hm
  have ne : r ≠ [] := by
    rintro rfl
    obtain ⟨d,he⟩ := last
    have eq : (u,v)=(x,t) := by simpa using List.append_inj_right' he (by simp)
    exact hx ((Prod.mk.inj eq).1 ▸ (show B u from hu))
  have last' := suffix_last (p:=l++[(u,v)]) (q:=r) (x:=x) (t:=t) (by simpa using last) ne
  obtain ⟨z,a,b,rfl,wa,wb,hz,hw,he⟩ := ih r.length (by simp at hn;omega) hv wr last' rfl
  exact ⟨z,l++(u,v)::a,b,by simp,wl.append (.cons adj wa),wb,hz,hw,he⟩

end RestorableShortestPaths.Cutoff
