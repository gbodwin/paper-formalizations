import VFTEmulators.Slots
import VFTEmulators.Counting

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V}
  {w : Weight V} {f t T k : ℕ} {a : Charges V} {e : Sym2 V} {s : Ledger V}
  {W : Sym2 V → ℝ≥0∞}

theorem recorded_prefix (recorded : Recorded G w f t T a s) (he : e ∈ s.1) :
    ∃ (u : Ledger V) (r : List (Sym2 V)), s.1 = u.1 ++ e :: r ∧
      Recorded G w f t T a u ∧ needed G w f t T u e := by
  induction recorded with
  | start => simp at he
  | @add v b h n ih =>
    have mem : e ∈ v.1 ++ [b] := he
    rcases List.mem_append.mp mem with m|m
    · obtain ⟨u,r,eq,prev,must⟩ := ih m
      exact ⟨u,r ++ [b],by simp [book,eq],prev,must⟩
    have eq := List.mem_singleton.mp m
    subst b
    exact ⟨v,[],rfl,h,n⟩

theorem revise_sublist (es : List (Sym2 V)) (v : Ledger V) :
    (es.foldl (revise G w f t T a) v).1.Sublist (v.1 ++ es) := by
  induction es generalizing v with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons]
    apply (ih _).trans
    unfold revise
    split
    · simp [book]
    exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self ..)

theorem chronological (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f t T : ℕ) (a : Charges V) :
    let h := (frozen G W f t T a).1
    h.Nodup ∧ h.Pairwise (fun x y => W x ≤ W y) := by
  intro h
  have sub : h.Sublist (schedule G W) := revise_sublist (G := G) (w := undirected W)
    (f := f) (t := t) (T := T) (a := a) (schedule G W) ([],0)
  exact ⟨(ordered G W).2.1.sublist sub,(ordered G W).1.sublist sub⟩

omit [Fintype V] in
theorem idx_prefix (l r : List (Sym2 V)) (e a : Sym2 V)
    (nd : (l ++ e :: r).Nodup) :
    (l ++ e :: r).idxOf a < (l ++ e :: r).idxOf e ↔ a ∈ l := by
  have ne : e ∉ l := fun h => (List.nodup_append.mp nd).2.2 e h e (by simp) rfl
  rw [List.idxOf_append_of_notMem ne,List.idxOf_cons_self,Nat.add_zero]
  by_cases m : a ∈ l
  · rw [List.idxOf_append_of_mem m]
    exact List.idxOf_lt_length_iff
  rw [List.idxOf_append_of_notMem m]
  simp [m]

theorem useful_reverse (W : Sym2 V → ℝ≥0∞) (G H : Graph V) (F : Finset V) (x y : V) :
    useful G H (undirected W) t F x y = useful G H (undirected W) t F y x := by
  have sym : ∀ i j, undirected W i j = undirected W j i := fun _ _ => congrArg W Sym2.eq_swap
  ext p
  rw [useful_iff,useful_iff]
  unfold cost
  rw [reverse_cost (reverse_cost sym G) _ x y,sym x y]

theorem needs_endpoints {u v : V} (n : needed G (undirected W) f t T s s(u,v)) :
    Adj G u v ∧ ∃ F, forces G s.1.toFinset (undirected W) f t u v F ∧
      mass G s.1.toFinset (undirected W) s.2 t F u v < T := by
  obtain ⟨x,y,F,eq,g,h,lt⟩ := n
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨g,F,h,lt⟩
  obtain ⟨sz,hx,hy,far⟩ := h
  refine ⟨g.rev,F,⟨sz,hy,hx,?_⟩,?_⟩
  · have sym : ∀ i j, undirected W i j = undirected W j i := fun _ _ => congrArg W Sym2.eq_swap
    unfold cost
    rw [reverse_cost (reverse_cost sym G) _ y x,sym y x]
    exact far
  unfold mass
  rw [useful_reverse]
  exact lt

variable {B : Type*} {J : Graph B} {π : B → V}

def historyRank (π : B → V) (l : List (Sym2 V)) (e : Sym2 B) :=
  l.idxOf (projectEdge π e)

theorem lifted_records (π : B → V) (J : Graph B)
    (s : Ledger V) (eq : s = frozen G W f (2*k-1) T a)
    (lift : ∀ e ∈ J, projectEdge π e ∈ s.1) :
    ∃ (F : Sym2 B → Finset V) (pref : Sym2 B → Ledger V),
      GreedyRecord J π (historyRank π s.1) F f k G W (fun e => (pref e).1.toFinset) ∧
      ∀ e ∈ J, Recorded G (undirected W) f (2*k-1) T a (pref e) ∧
        (pref e).1 <+: s.1 ∧
        mass G (pref e).1.toFinset (undirected W) (pref e).2 (2*k-1) (F e)
          (leftEnd π e) (rightEnd π e) < T ∧
        ∀ b ∈ J, (projectEdge π b ∈ (pref e).1 ↔
          historyRank π s.1 b < historyRank π s.1 e) := by
  have order : s.1.Nodup ∧ s.1.Pairwise (fun x y => W x ≤ W y) := eq.symm ▸ chronological G W f (2*k-1) T a
  have recorded : Recorded G (undirected W) f (2*k-1) T a s := eq.symm ▸ frozen_record G W f (2*k-1) T a
  have choose : ∀ e ∈ J, ∃ (u : Ledger V) (F : Finset V) (r : List (Sym2 V)),
      s.1 = u.1 ++ projectEdge π e :: r ∧
      Recorded G (undirected W) f (2*k-1) T a u ∧ Adj G (leftEnd π e) (rightEnd π e) ∧
      forces G u.1.toFinset (undirected W) f (2*k-1) (leftEnd π e) (rightEnd π e) F ∧
      mass G u.1.toFinset (undirected W) u.2 (2*k-1) F (leftEnd π e) (rightEnd π e) < T := by
    intro e he
    obtain ⟨u,r,p,h,n⟩ := recorded_prefix recorded (lift e he)
    obtain ⟨g,F,force,lt⟩ := needs_endpoints n
    exact ⟨u,F,r,p,h,g,force,lt⟩
  choose! u F r info using choose
  have priorEdge : ∀ e ∈ J, ∀ b ∈ J, (projectEdge π b ∈ (u e).1 ↔
      historyRank π s.1 b < historyRank π s.1 e) := by
    intro e he b _
    have nd := order.1
    unfold historyRank
    rw [(info e he).1] at nd ⊢
    exact (idx_prefix _ _ _ _ nd).symm
  refine ⟨F,u,⟨fun e he => (info e he).2.2.2.1,fun e he => (info e he).2.2.1,?_⟩,
    fun e he => ⟨(info e he).2.1,⟨_,(info e he).1.symm⟩,(info e he).2.2.2.2,priorEdge e he⟩⟩
  intro e he b hb lt
  have mem := (priorEdge e he b hb).mpr lt
  have ord := order.2
  rw [(info e he).1] at ord
  exact ⟨⟨(info b hb).2.2.1.1,List.mem_toFinset.mpr mem⟩,
    (List.pairwise_append.mp ord).2.2 _ mem (projectEdge π e) (by simp)⟩

end
end VFTEmulators
