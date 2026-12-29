import Boards
namespace Steal
variable {X : Type} {R B : Goal X} {i : X}
open Tile

def Winning (W : Goal X) (x : X) := Force W W false (put nil x) nil
def Optimal (W : Goal X) (x : X) := ∀ y, Winning W y → Winning W x

theorem identicalFirst (xs : List X) (c : Covers xs) (u : Up R)
    (d : Dual R R) (empty : ¬ R nil) : ∃ x, Winning R x := by
  have s : Sep (nil : Hand X) nil := fun _ h => False.elim h
  have h := (determined xs c u u d s).resolve_right (by
    intro z
    have a : Hold R R nil nil := ⟨nil,fun _ h => h,s,z⟩
    -- If the second player could win, the first could adopt that defense.
    exact (holdDefense u d).blocks z (.inl a))
  cases h with
  | done a _ => exact False.elim (empty a)
  | play _ _ h => exact ⟨_,h⟩

theorem pairFirst (xs : List X) (c : Covers xs) (u : Up R) (v : Up B) (d : Dual R B) :
    ∃ x, Winning (pair R B) x :=
  identicalFirst _ (listTiles xs c) (pairUp u v) (lemma23 d) (by simp [pair,nil])

def Reply (W : Goal X) (x y : X) :=
  x ≠ y ∧ ¬ W (put nil x) ∧ Force W W false (put nil y) (put nil x)

theorem blueReply (xs : List X) (c : Covers xs) (u : Up R) (v : Up B) (d : Dual R B)
    (blue : Force B R false nil nil) (x : Tile X) (ne : x ≠ b) :
    Reply (pair R B) x b := by
  have z : both R B (put nil b) nil :=
    ⟨.inl rfl,id,fun k => by
      rw [viewB,viewNil]; exact ⟨nil,fun _ h => h,fun _ h => False.elim h,blue⟩⟩
  have q := blueDefense u d
  have g : Free nil (put (nil : Board X) x) b := by simp [Free,nil,put,Ne.symm ne]
  have f : Free nil (put (nil : Board X) b) x := by simp [Free,nil,put,ne]
  have ready := q.step z x f
  have no : ¬ pair R B (put nil x) := by
    rcases ready with l|⟨_,_,l⟩ <;> exact q.safe l
  refine ⟨ne,no,?_⟩
  have sep : Sep (put (nil : Board X) x) (put nil b) := by simp [Sep,put,nil,ne]
  apply (determined _ (listTiles xs c) (pairUp u v) (pairUp u v) (lemma23 d) sep).resolve_left
  intro h
  cases h with
  | done w _ => exact no w
  | @play _ _ i _ fi cont =>
    by_cases e : i = r
    · subst i
      apply q.blocks cont
      have lift : ∀ A, both R B A (put nil x) → both R B A (put (put nil x) r) := by
        rintro A ⟨a,n,l⟩
        exact ⟨a,by simp [put] at *; grind,fun k => by rw [viewR]; exact l k⟩
      rcases ready with l|⟨j,fj,l⟩
      · exact .inl (lift _ l)
      · by_cases jr : j = r
        · subst j
          left
          exact ⟨.inl rfl,by simp [put,nil,Ne.symm ne],fun k => by
            rw [viewR]; have h := l.2.2 k; rw [viewR] at h; exact h⟩
        · exact .inr ⟨j,⟨fj.1,by
            rintro (eq|p)
            · exact jr eq
            · exact fj.2 p⟩,lift _ l⟩
    · by_cases xr : x = r
      · subst x
        have z' : both R B (put nil b) (put nil r) :=
          ⟨.inl rfl,g.2,fun k => by rw [viewR]; exact z.2.2 k⟩
        exact q.blocks cont (q.step z' i fi)
      · have free : Free (put (nil : Board X) b) (put (put nil x) i) r := by
          simp [Free,put,nil,Ne.symm e,Ne.symm xr]
        cases cont with
        | done a _ =>
          have ib : i ≠ b := by intro eq; exact fi.2 (.inl eq)
          simp [pair,put,nil,Ne.symm e,Ne.symm xr,Ne.symm ib,Ne.symm ne] at a
        | wait _ _ nxt => exact (nxt r free).clear (.inl ⟨.inl rfl,.inr (.inl rfl)⟩)

theorem lemma24 (xs : List X) (c : Covers xs) (u : Up R) (v : Up B) (d : Dual R B)
    (blue : Force B R false nil nil) (x : Tile X) :
    Winning (pair R B) x ↔ x = b := by
  have z : both R B (put nil b) nil :=
    ⟨.inl rfl,id,fun k => by
      rw [viewB,viewNil]; exact ⟨nil,fun _ h => h,fun _ h => False.elim h,blue⟩⟩
  have q := blueDefense u d
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,no,k⟩ := blueReply xs c u v d blue x ne
    have f : Free nil (put (nil : Board X) x) b := by simp [Free,nil,put,Ne.symm ne]
    exact (holdDefense (pairUp u v) (lemma23 d)).blocks h
      (.inr ⟨b,f,_,fun _ a => a,by simp [Sep,put,nil,Ne.symm ne],k⟩)
  · rintro rfl
    have s : Sep (nil : Board X) (put nil b) := fun _ h => False.elim h
    exact (determined _ (listTiles xs c) (pairUp u v) (pairUp u v)
      (lemma23 d) s).resolve_left (fun h => q.blocks h z)

theorem redBlock (v : Up B) (d : Dual R B) (red : Force R B true nil nil) :
    ¬ Force (pair R B) (pair R B) true (put nil b) (put nil r) := by
  intro attack
  have nr : ¬ B nil := red.clear
  have nb : ¬ pair R B (put nil b) := by simp [pair,put,nil] at *; grind
  cases attack with
  | done w _ => exact nb w
  | @play _ _ i _ f cont =>
    obtain ⟨k,eq⟩ : ∃ k, view (put (put nil b) i) k = (nil : Hand X) ∧
        ¬ put (put nil b) i r := by
      cases i with
      | r | b => simp [Free,put] at f
      | cell j x =>
        exact ⟨!j,by rw [viewOther _ _ (by cases j <;> decide),viewB,viewNil],
          by simp [put,nil]⟩
    apply (redDefense v d k).blocks cont
    change Ready _ _ _
    rcases ready_of_force red (C := nil) (fun _ a => a) (fun _ a => False.elim a)
        with l|⟨x,g,l⟩
    · exact .inl ⟨.inl rfl,eq.2,by rw [eq.1,viewR,viewNil]; exact l⟩
    · right
      refine ⟨cell k x,?_,.inr (.inl rfl),eq.2,?_⟩
      · change Free (view (put nil r) k) (view (put (put nil b) i) k) x
        rw [viewR,eq.1,viewNil]; exact g
      · rw [viewCell,viewR,viewNil,eq.1]; exact l


theorem redReply (xs : List X) (c : Covers xs) (u : Up R) (v : Up B) (d : Dual R B)
    (red : Force R B true nil nil) : Reply (pair R B) b r := by
  have nr : ¬ B nil := red.clear
  exact ⟨by simp,by simp [pair,put,nil] at *; grind,
    (determined _ (listTiles xs c) (pairUp u v) (pairUp u v) (lemma23 d)
      (by simp [Sep,put,nil])).resolve_left (redBlock v d red)⟩

theorem lemma25 (v : Up B) (d : Dual R B) (red : Force R B true nil nil) :
    ¬ Winning (pair R B) b := by
  intro h
  have nr : ¬ B nil := red.clear
  have nb : ¬ pair R B (put nil b) := by simp [pair,put,nil] at *; grind
  cases h with
  | done w _ => exact nb w
  | wait _ _ next =>
    have attack := next r (by simp [Free,put,nil])
    exact redBlock v d red attack

theorem decodeHex (xs : List X) (c : Covers xs) (u : Up R) (v : Up B)
    (d : Dual R B) (x : Tile X) (o : Optimal (pair R B) x) :
    x ≠ b ↔ Force R B true nil nil := by
  obtain ⟨y,w⟩ := pairFirst xs c u v d
  have a := o y w
  constructor
  · intro n
    exact (determined xs c u v d (fun _ h => False.elim h)).resolve_right
      (fun z => n ((lemma24 xs c u v d z x).mp a))
  · rintro win rfl
    exact lemma25 v d win a
end Steal
