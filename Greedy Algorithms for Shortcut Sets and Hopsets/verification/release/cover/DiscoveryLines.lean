import ReverseRank
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}

def Inside (p : Book) (x y : ℕ) := (x,y) ∈ p.edges

theorem Walk.mono {D : Net} (h : Walk G x y xs) (inc : ∀ a b, G a b → D a b) :
    Walk D x y xs := by
  induction h with
  | stop => exact .stop _
  | step e _ ih => exact .step (inc _ _ e) ih

structure Log (p : Book) : Prop where
  rooted : ∀ x ∈ p.seen, p.owner (p.owner x)=p.owner x
  endAt : ∀ x ∈ p.seen, p.owner (p.tip (p.owner x))=p.owner x
  early : ∀ x ∈ p.seen, p.order x < p.seen.length
  localEdge : ∀ a b, Inside p a b →
    a ∈ p.seen ∧ b ∈ p.seen ∧ p.owner a=p.owner b ∧ p.order a < p.order b
  row : ∀ r ∈ p.seen, p.owner r=r → ∃ xs, Walk (Inside p) r (p.tip r) xs ∧
    ∀ v ∈ p.seen, p.owner v=r → v∈xs ∨ v=p.tip r

theorem Log.push (h : Log p) (b : Bounds V p) (fresh : x∉p.seen) : Log (p.push x) := by
  have old (a) (ha : a∈p.seen) : (p.push x).order a=p.order a :=
    ite_eq_right (by rintro rfl;contradiction)
  have curr (ne : p.live≠[]) : p.owner p.cur=p.cur ∧ p.owner (p.tip p.cur)=p.cur := by
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
    have s : z ∈ p.seen := List.mem_append_left _ hz
    rw [←b.active z hz];exact ⟨h.rooted _ s,h.endAt _ s⟩
  have cls : (p.push x).owner (p.root x)=p.root x := by
    unfold Book.root;split
    · rw [owner_now,Book.root,ite_eq_left (by assumption)]
    rename_i ne
    rw [owner_old fresh (b.current ne).1];exact (curr ne).1
  have endeq : (p.push x).tip (p.root x)=x := ite_eq_left rfl
  have unchanged (r) (ne : p.root x ≠ r) : (p.push x).tip r=p.tip r := ite_eq_right ne
  have now : (p.push x).order x=p.seen.length := ite_eq_left rfl
  have inc (a z) (e : Inside p a z) : Inside (p.push x) a z := by
    unfold Inside Book.push
    dsimp only;split
    · exact e
    exact List.mem_append_left _ e
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|m
    · rw [owner_now];exact cls
    rw [owner_old fresh m,owner_old fresh (b.owner _ m)];exact h.rooted _ m
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|m
    · rw [owner_now,endeq,owner_now]
    rw [owner_old fresh m]
    by_cases e : p.root x=p.owner a
    · rw [←e,endeq,owner_now]
    rw [unchanged _ e,owner_old fresh (b.tip a m)];exact h.endAt _ m
  · intro a ha
    rw [push_seen,List.length_cons]
    rcases List.mem_cons.mp ha with rfl|m
    · rw [now];omega
    rw [old _ m];exact Nat.lt_succ_of_lt (h.early _ m)
  · intro a z e
    have cases : Inside p a z ∨ (p.live≠[] ∧ a=p.tip p.cur ∧ z=x) := by
      simp only [Inside,Book.push] at e;split at e
      · exact Or.inl e
      rcases List.mem_append.mp e with l|l
      · exact Or.inl l
      exact Or.inr ⟨by assumption,Prod.mk.inj (List.mem_singleton.mp l)⟩
    rcases cases with g|⟨ne,rfl,rfl⟩
    · obtain ⟨u,v,a1,a2⟩ := h.localEdge _ _ g
      rw [owner_old fresh u,owner_old fresh v,old _ u,old _ v]
      exact ⟨List.mem_cons_of_mem _ u,List.mem_cons_of_mem _ v,a1,a2⟩
    have ma := (b.current ne).2
    rw [owner_old fresh ma,owner_now,old _ ma,now,Book.root,ite_eq_right ne]
    exact ⟨List.mem_cons_of_mem _ ma,List.mem_cons_self,(curr ne).2,h.early _ ma⟩
  intro r mr rr
  by_cases eq : p.root x=r
  · subst r
    rw [endeq]
    by_cases nil : p.live=[]
    · rw [Book.root,ite_eq_left nil]
      refine ⟨[],.stop _,fun v hv ev => ?_⟩
      rcases List.mem_cons.mp hv with e|m
      · exact Or.inr e
      rw [owner_old fresh m] at ev
      exact False.elim (fresh (ev ▸ b.owner _ m))
    rw [Book.root,ite_eq_right nil]
    obtain ⟨ys,w,whole⟩ := h.row p.cur (b.current nil).1 (curr nil).1
    have edge : Inside (p.push x) (p.tip p.cur) x := by simp [Inside,Book.push,nil]
    refine ⟨_,(w.mono inc).cat (.step edge (.stop x)),fun v hv ev => ?_⟩
    rcases List.mem_cons.mp hv with e|m
    · exact Or.inr e
    rw [owner_old fresh m] at ev
    rcases whole _ m ev with ok|ok
    · exact Or.inl (List.mem_append_left _ ok)
    exact Or.inl (List.mem_append_right _ (List.mem_singleton.mpr ok))
  have mem : r∈p.seen := by
    rcases List.mem_cons.mp mr with rfl|m
    · rw [owner_now] at rr;contradiction
    exact m
  rw [owner_old fresh mem] at rr
  obtain ⟨ys,w,whole⟩ := h.row r mem rr
  rw [unchanged _ eq]
  refine ⟨ys,w.mono inc,fun v hv ev => ?_⟩
  rcases List.mem_cons.mp hv with rfl|m
  · rw [owner_now] at ev;contradiction
  rw [owner_old fresh m] at ev
  exact whole _ m ev

end ShortcutRAM.Components
