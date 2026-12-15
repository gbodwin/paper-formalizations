import OnlineReachabilityPreservers.ZoneAmberSelect

/-! Compare against all two-step competitors and restrict the conclusion along sublists. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
variable {kept : Fin p → List (Fin n)} {u v y w : Fin n} {i b a d : Fin p}

theorem First.unique (h : First rows i b u y v) (g : First rows a d u w v)
    (l : Before rows i u y) (r : Before rows b y v)
    (s : Before rows a u w) (t : Before rows d w v) :
    i = a ∧ b = d ∧ y = w := by
  rcases h.2 _ _ _ s t with lt|⟨e,k⟩
  · rcases g.2 _ _ _ l r with gt|⟨e,_⟩
    · exact (lt_asymm lt gt).elim
    exact (lt.ne e.symm).elim
  subst d
  rcases k with wy|⟨eq,same⟩
  · rcases g.2 _ _ _ l r with gt|⟨_,yw|⟨e,_⟩⟩
    · exact (lt_irrefl _ gt).elim
    · exact (lt_asymm wy.2.2 yw.2.2).elim
    exact (listBefore_ne wy e.symm).elim
  exact ⟨same.symm,rfl,eq.symm⟩

def Regular (rows : Fin p → List (Fin n)) := ∀ t : Corner rows, Screen t

def lift (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (t : Corner kept) : Corner rows :=
  ⟨t.x,t.y,t.z,t.i,t.j,t.k,t.ij,t.ik,t.jk,
    listBefore_of_sublist (ss _) (sub _) t.xy,
    listBefore_of_sublist (ss _) (sub _) t.yz,
    listBefore_of_sublist (ss _) (sub _) t.zx⟩

theorem Selected.regular (sel : Selected rows kept) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i)) : Regular kept := by
  have up {j x z} (h : Before kept j x z) : Before rows j x z :=
    listBefore_of_sublist (ss _) (sub _) h
  intro t u v s e
  have st : Step (lift ss sub t) u := ⟨s.left.imp_right up,up s.right⟩
  have h := sel.screen one free (r := lift ss sub t) ⟨t.xy.2.1,t.yz.2.1,t.zx.2.1⟩ u v st (up e)
  refine ⟨fun ⟨a,f⟩ => h.1 ⟨a,up f⟩,?_⟩
  intro a d w l r
  rcases h.2 _ _ _ (up l) (up r) with lt|⟨eq,wy|ok⟩
  · exact Or.inl lt
  · change t.j = d at eq
    subst d
    rcases listBefore_total (paths := kept) (i := t.j) r.1 e.1 (listBefore_ne wy) with earlier|later
    · exact Or.inr ⟨rfl,Or.inl earlier⟩
    exact (lt_asymm wy.2.2 (up later).2.2).elim
  exact Or.inr ⟨eq,Or.inr ok⟩

end OnlineReachabilityPreservers.Amber
