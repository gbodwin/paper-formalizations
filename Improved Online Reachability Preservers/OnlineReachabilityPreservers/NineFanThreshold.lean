import OnlineReachabilityPreservers.NineFanArms

/-! A common threshold separates the long entrances and six-step returns.
The two sides can avoid independently chosen sets of paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

def Rich (rows : Family n p) (i : Fin p) (v : Fin n) (h : ℕ) :=
  ∀ B : Finset (Fin p), i ∉ B → B.card ≤ h → ∀ m, Has rows i v B m

def Upper (rows : Family n p) (i : Fin p) (v : Fin n) (h : ℕ) (P : Fin p) :=
  ∀ B : Finset (Fin p), i ∉ B → B.card ≤ h →
    ∃ S a, P ≤ S ∧ Entrance rows 3 v i S a ∧ Avoid B (S :: a)

def Lower (rows : Family n p) (i : Fin p) (v : Fin n) (h : ℕ) (P : Fin p) :=
  ∀ B : Finset (Fin p), i ∉ B → B.card ≤ h →
    ∃ b, Loop rows i v P 6 b ∧ Avoid B b

theorem weaken (e : Loop rows i v R t b) (le : R ≤ S) : Loop rows i v S t b := by
  obtain ⟨y,s,r,d,l⟩ := e
  exact ⟨y,s,r.mono (fun _ _ _ step => step) (fun _ _ h eq => (h eq).trans_le le),d,l⟩

theorem threshold (many : Rich rows i v (2*h)) :
    ∃ P, Upper rows i v h P ∧ Lower rows i v h P := by
  classical
  let choices := univ.filter (Upper rows i v h)
  have nonempty : choices.Nonempty := by
    refine ⟨⟨0,Nat.zero_lt_of_lt i.isLt⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro B off le
    obtain ⟨_,S,a,b,_,e,_,safe,_⟩ := many B off (by omega) .pair
    exact ⟨S,a,Fin.mk_le_mk.mpr (Nat.zero_le _),e,safe⟩
  let P := choices.max' nonempty
  have on := (mem_filter.mp (show P ∈ choices from max'_mem choices nonempty)).2
  refine ⟨P,on,?_⟩
  intro B off size
  by_contra no
  have later (C : Finset (Fin p)) (clear : i ∉ C) (fit : C.card ≤ h) :
      ∃ S a, P < S ∧ Entrance rows 3 v i S a ∧ Avoid C (S :: a) := by
    have bound : (B ∪ C).card ≤ 2*h := (card_union_le ..).trans (by omega)
    obtain ⟨R,S,a,b,lt,step,back,front,tail⟩ :=
      many (B ∪ C) (by simp [off,clear]) bound .pair
    have gt : P < R := lt_of_not_ge fun le => no ⟨b,weaken back le,
      fun j hj hit => tail j hj (mem_union_left _ hit)⟩
    exact ⟨S,a,gt.trans lt,step,fun j hj hit => front j hj (mem_union_right _ hit)⟩
  obtain ⟨S,_,lt,_⟩ := later ∅ (by simp) (by simp)
  let Q : Fin p := ⟨P.val+1,by omega⟩
  have large : P < Q := by change P.val < P.val+1; omega
  have hit : Q ∈ choices := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro C miss fit
    obtain ⟨T,a,after,e,away⟩ := later C miss fit
    exact ⟨T,a,Fin.le_iff_val_le_val.mpr (show P.val+1 ≤ T.val by omega),e,away⟩
  exact large.not_ge (le_max' choices Q hit)

theorem prior (free : HalfBridgeFree (Before rows) 9)
    (e : Entrance rows 3 v i R a) : R < i := by
  obtain ⟨len,nd,x,u,river,pref,last⟩ := e
  obtain ⟨avoid,one⟩ := List.nodup_cons.mp nd
  have diff : i ≠ R := fun eq => avoid (by simp [eq])
  rcases lt_or_gt_of_ne diff with lt|lt
  · have g : Guarded rows (fun j z => z = v → j < R) x v (a ++ [i]) :=
      (pref.mono (H := fun j z => z = v → j < R)
        (fun _ _ _ h => h) (fun _ _ ne eq => (ne eq).elim)).append
          (.cons ⟨last,fun _ => lt⟩ (.nil _))
    have nd' : (a ++ [i]).Nodup := by
      apply List.nodup_append_comm.mpr
      exact List.nodup_cons.mpr ⟨fun m => avoid (List.mem_cons.mpr (.inr m)),(List.nodup_cons.mp one).2⟩
    obtain ⟨d,le,B,id,early⟩ := g.bridge nd' (by simp [Ne.symm diff,(List.nodup_cons.mp one).1])
      river (show (a ++ [i]).length+1 ≤ 9 by simp; omega)
    exact (free le B (by rw [id];exact early rfl)).elim
  exact lt

end OnlineReachabilityPreservers.NineFan
