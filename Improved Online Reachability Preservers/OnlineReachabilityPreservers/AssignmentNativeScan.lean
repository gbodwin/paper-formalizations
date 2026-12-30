import OnlineReachabilityPreservers.AssignmentNativeTrial

/-! Charge both cardinality scans and the native forward purchase. -/
namespace OnlineReachabilityPreservers.AssignmentTrial
open OfflineNativeDecision (Symbol Word flag token rows Arc)
open StateTransition Turing Turing.TM2.Stmt StackIndexEmbedding
open StackMachineTag (Program)

variable (W : Forward)

theorem fields_cons (x : Symbol) (w : Word) :
    fields (x::w) = fields w + if x = token none then 1 else 0 := by
  by_cases eq : x = token none <;> simp [fields,eq]

theorem fields_rows {n : ℕ} (G : List (Arc n)) : fields (rows G) = 2*G.length := by
  have skip (k : ℕ) (w : Word) : fields (units k ++ w) = fields w := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change fields (flag true :: (units k ++ w)) = _
      rw [fields_cons,ih]
      rfl
  induction G with
  | nil => rfl
  | cons e G ih =>
    obtain ⟨u,v⟩ := e
    change fields (units u.val ++ token none :: (units v.val ++ token none :: rows G)) = _
    rw [skip,fields_cons,skip,fields_cons,ih,List.length_cons]
    simp only [ite_true]
    omega

def counting (s : Frame) (f : Bool) (g temp : Word) (count : ℕ) : Frame :=
  {s with work := Function.update s.work 8 g, temp, old := if f then s.old else units count, new := if f then units count else s.new}

def scanStep (s : Frame) (f : Bool) (x : Symbol) (w tmp : Word) (c : ℕ) :
    Run W (.scan f) (counting s f (x::w) tmp c) (some (.scan f))
      (counting s f w (x::tmp) (c + if x = token none then 1 else 0)) 1 := by
  let t := tapes (counting s f (x::w) tmp c)
  let u := Function.update (Function.update t (child 8) w) (a 0) (x::tmp)
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (cond (decide (some x = some (token none)))
    (⟨some (.scan f),idle W,Function.update u (if f then a 2 else a 1) (flag true::u (if f then a 2 else a 1))⟩ : (machine W).Cfg)
    ⟨some (.scan f),idle W,u⟩) = _
  have count : u (if f then a 2 else a 1) = units c := by cases f <;> rfl
  rw [count]
  unfold u t
  rw [set_work,set_temp]
  by_cases eq : x = token none
  · subst x
    cases f
    · change some (⟨some (.scan false),idle W,Function.update _ (a 1) (flag true::units c)⟩ : (machine W).Cfg) = _
      rw [set_old]
      simp only [counting,Function.update_idem]
      rfl
    · change some (⟨some (.scan true),idle W,Function.update _ (a 2) (flag true::units c)⟩ : (machine W).Cfg) = _
      rw [set_new]
      simp only [counting,Function.update_idem]
      rfl
  · simp only [Option.some.injEq,eq,decide_false,Bool.cond_false,ite_false,counting,Function.update_idem]
    rfl

def scanRun (s : Frame) (f : Bool) (w tmp : Word) (c : ℕ) :
    Run W (.scan f) (counting s f w tmp c) (some (.restore f))
      (counting s f [] (w.reverse ++ tmp) (c + fields w)) (w.length+1) := by
  induction w generalizing tmp c with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some (.restore f),idle W,
      Function.update (tapes (counting s f [] tmp c)) (child 8) []⟩ : (machine W).Cfg) = _
    rw [set_work]
    simp only [counting,Function.update_idem]
    rfl
  | cons x w ih =>
    have all := chain (scanStep W s f x w tmp c) (ih (x::tmp) _)
    rw [fields_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show c + (fields w + if x = token none then 1 else 0) =
      c + (if x = token none then 1 else 0) + fields w by omega]
    simpa only [Nat.add_comm 1] using all

def counted (s : Frame) (f : Bool) (k : ℕ) :=
  {s with old := if f then s.old else units k, new := if f then units k else s.new}

def countRun (s : Frame) (f : Bool) (w : Word) (src : s.work 8 = w) (scratch : s.temp = [])
    (free : (if f then s.new else s.old) = []) :
    Run W (.scan f) s (some (if f then .cancel else .buy W.entry))
      (counted s f (fields w)) (w.length+1+(w.length+1)) := by
  have init : counting s f w [] 0 = s := by
    unfold counting
    rw [← src,Function.update_eq_self,← scratch]
    cases f
    · change s.old = [] at free
      change {s with old := []} = s
      rw [← free]
    · change s.new = [] at free
      change {s with new := []} = s
      rw [← free]
  have scan := scanRun W s f w [] 0
  rw [init,Nat.zero_add,List.append_nil] at scan
  let t := tapes (counting s f [] w.reverse (fields w))
  have move := (restore W f).runAll (host := program W) rfl w.reverse t rfl rfl
  have shape : (restore W f).afterTapes w.reverse [] t = tapes (counted s f (fields w)) := by
    change Function.update (Function.update t (child 8) ([] ++ w.reverse.reverse ++ [])) (a 0) [] = _
    unfold t
    rw [List.reverse_reverse,List.nil_append,List.append_nil,set_work,set_temp]
    simp only [counting,counted,Function.update_idem,← src,Function.update_eq_self,scratch]
  rw [shape,List.length_reverse] at move
  exact chain scan move

noncomputable def buyRun (s : Frame) {g h : Fin 94 → Word} {time : ℕ}
    (r : EvalsToInTime (TM2.step W.code) ⟨some W.entry,W.init,g⟩ (some ⟨none,W.init,h⟩) time) :
    Run W (.buy W.entry) {s with work := g} (some (.scan true)) {s with work := h} time := by
  have call := mountedReturn_run child (tag W) (.scan true) (tapes s) (base := W.code)
    (host := program W) (fun _ => rfl) r
  have same (w : Fin 94 → Word) :
      tapesAt child (fun i => (w i).map (tag W).writeSymbol) (tapes s) = tapes {s with work := w} := by
    funext i
    rcases i with j|j
    · change tapesAt child _ _ (child j) = _
      rw [tapesAt_image]
      exact List.map_id _
    · rw [tapesAt_extra _ _ _ (by intro k e; cases e)]
      rfl
  change EvalsToInTime (machine W).step ⟨some (.buy W.entry),idle W,
      tapesAt child (fun i => (g i).map (tag W).writeSymbol) (tapes s)⟩
    (some ⟨some (.scan true),idle W,
      tapesAt child (fun i => (h i).map (tag W).writeSymbol) (tapes s)⟩) time at call
  rw [same,same] at call
  exact call

end OnlineReachabilityPreservers.AssignmentTrial
