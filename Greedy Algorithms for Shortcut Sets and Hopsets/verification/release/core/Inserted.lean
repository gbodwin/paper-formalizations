import InitialGraph
namespace ShortcutRAM.Pre
open GreedyShortcuts DirectedPaths ChainFirst Cache FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m : Mem} {l : ℕ} {T : ChainDistance.Context (Fin c.n) (Fin l)}
variable {H : Finset (Fin c.n × Fin c.n)}

open E
def post (c : Config) (m : Mem) := act c testStop (act c tabulate m)

theorem lit_v (c : Config) (m : Mem) (i : Fin c.n) : (lit i.val).eval c m = i.val :=
  (space c).fits (by omega)

theorem price_read (s y v : Fin c.n) :
    (price (lit s.val) (lit y.val) (lit v.val)).eval c (post c m) =
    read c (act c tabulate m) s.val y.val v.val := by
  rw [price,E.eval,evalLoc (space c) s.isLt y.isLt v.isLt (lit_v _ _ s) (lit_v _ _ y) (lit_v _ _ v)]
  unfold post Cache.read; rw [frame _ _ _ (by decide +kernel)]

theorem flag (M : Model c T m H) (s v : Fin c.n) :
    (need (lit s.val) (lit v.val)).eval c (post c m) ≠ 0 ↔ (s,v) ∈ T.important := by
  unfold need post
  rw [E.eval,eval_index (space c) s.isLt v.isLt (lit_v _ _ s) (lit_v _ _ v),
    frame _ _ _ (by decide +kernel),frame _ _ _ (by decide +kernel)]
  exact M.demands s v

theorem color_post (M : Model c T m H) (x : Fin c.n) :
    (color (lit x.val)).eval c (post c m) = code (label T.chains x) := by
  unfold color post
  rw [E.eval,lit_v _ _ x,frame _ _ _ (by decide +kernel),frame _ _ _ (by decide +kernel),M.colors]

theorem overlap (M : Model c T m H) (u v : Fin c.n) :
    (shared (lit u.val) (lit v.val)).eval c (post c m) =
      ((label T.chains u).toFinset ∩ (label T.chains v).toFinset).card := by
  rw [← (M.cost u v).2.2]
  have col (x : Fin c.n) :
      (color (lit x.val)).eval c (post c m) = (color (lit x.val)).eval c m := by
    rw [color_post M,color,E.eval,lit_v _ _ x,M.colors]
  have ev (t : Mem) (op : Op) (a b : E) :
      (E.bin op a b).eval c t = word c (op.apply (a.eval c t) (b.eval c t)) := by rw [E.eval]
  have z : (0:E).eval c (post c m) = (0:E).eval c m := rfl
  simp only [shared,evalmul,ev,col,z]

theorem permit (M : Model c T m H) (s u v : Fin c.n) (hv : Reachable T.G s v) :
    (allowed (lit s.val) (lit u.val) (lit v.val)).eval c (post c m) ≠ 0 ↔
    label T.chains u = label T.chains v ∨ label T.chains v = none ∨ first T.chains s v = v := by
  have h := space c
  have b := M.bits 19 (by decide) (s.val*c.n+v.val)
  have hn : (need (lit s.val) (lit v.val)).eval c (post c m) ≤ 1 := by
    unfold need post
    rw [E.eval,eval_index h s.isLt v.isLt (lit_v _ _ s) (lit_v _ _ v),
      frame _ _ _ (by decide +kernel),frame _ _ _ (by decide +kernel),
      h.fits (by omega : rd m 19 (s.val*c.n+v.val) ≤ _+4*c.n*c.n*c.n)]
    exact b
  have eq (x y : ℕ) : word c (if x=y then 1 else 0) = if x=y then 1 else 0 :=
    h.fits (by split <;> omega)
  have z : (0:E).eval c (post c m) = 0 := h.fits (x:=0) (by omega)
  rw [← admit T s u v hv,← flag M,allowed,evaladd,evaladd,E.eval,color_post M,color_post M,
    E.eval,color_post M,z,Op.apply,Op.apply,eq,eq ]
  simp only [code_inj.eq_iff,
    show (code (label T.chains v) = 0) = (label T.chains v = none) from propext (code_inj.eq_iff (b:=none))]
  generalize (need (lit s.val) (lit v.val)).eval c (post c m) = d at hn ⊢
  have f (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
      word c (word c (x+y)+d) = x+y+d := by
    rw [h.fits (by omega : x+y ≤ _+4*c.n*c.n*c.n),h.fits (by omega : x+y+d ≤ _+4*c.n*c.n*c.n)]
  rw [f _ _ (by split <;> omega) (by split <;> omega)]
  split <;> split <;> grind

theorem price_limit (A : Initial c m (pos c)) (s y t : Fin c.n) :
    read c (act c tabulate m) s.val y.val t.val ≤ c.n+1 := by
  have hi := A.topo _ s.isLt
  rcases (exact_price (space c) hi s.isLt y.isLt t.isLt).2 with p|p
  · exact (cheapest (space c) hi y.isLt p).2.trans (Nat.add_le_add_right (pos_lt t.isLt).le _)
  exact p.1.le

theorem calc_cell (M : Model c T m H) (A : Initial c m (pos c)) (s t u v : Fin c.n)
    (hst : Reachable T.G s t) :
    (cell (price (lit s.val) (lit s.val) (lit t.val)) (price (lit s.val) (lit s.val) (lit u.val))
      (price (lit s.val) (lit v.val) (lit t.val)) (shared (lit u.val) (lit v.val))).eval c (post c m) =
    min (T.distance H s t) (read c (act c tabulate m) s.val s.val u.val +
      read c (act c tabulate m) s.val v.val t.val -
      ((label T.chains u).toFinset ∩ (label T.chains v).toFinset).card) := by
  have ho : read c (act c tabulate m) s.val s.val t.val ≤ c.n := by
    obtain ⟨q,hq⟩ := T.reachable_graph H hst
    have r := M.forward (reachable_refl _ s) q hq
    exact ((exact_price (space c) (A.topo _ s.isLt) s.isLt s.isLt t.isLt).1 _ r).trans
      ((cheapest (space c) (A.topo _ s.isLt) s.isLt r).2.trans (pos_lt t.isLt))
  have hc : ((label T.chains u).toFinset ∩ (label T.chains v).toFinset).card ≤ 1 := by
    refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
    cases label T.chains u <;> simp
  rw [machine_cell _ _ _ _ _ _ (some _) (some _) ((price_read s s t).trans_le ho)
    (price_read s s u) (price_read s v t) ((overlap M u v).trans_le hc)
    ((price_read s s u).trans_le (price_limit A _ _ _))
    ((price_read s v t).trans_le (price_limit A _ _ _))]
  simp only [price_read,overlap M,M.price A hst]
  rfl

theorem contribution_eq (M : Model c T m H) (A : Initial c m (pos c)) (s t u v : Fin c.n)
    (huv : (u,v) ∈ candidates T.G) (hst : (s,t) ∈ T.important) :
    entryPrice c (post c m) u.val v.val s.val t.val = T.distance (insert (u,v) H) s t := by
  have hr := (T.important_spec hst).1
  have ho : T.distance H s t ≤ c.n := by
    have h := bounded_rows (space c) A.toInputRows _ s.isLt _ t.isLt
    rw [observed_eq (space c) _ s.isLt t.isLt,ite_eq_right ((M.demands s t).mpr hst),M.price A hr] at h
    exact h
  have hc : ((label T.chains u).toFinset ∩ (label T.chains v).toFinset).card ≤ 1 := by
    refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
    cases label T.chains u <;> simp
  unfold entryPrice
  dsimp only
  rw [ite_eq_right ((flag M s t).mpr hst)]
  by_cases hsu : Reachable T.G s u
  · have hsv := reachable_trans hsu ((mem_candidates _ _).mp huv).2
    split
    · rename_i z
      rw [price_read,M.price A hr,T.distance_insert_eq_of_no_admitted_route M.legal huv hr
        (fun h => (permit M s u v hsv).mpr h.2.1 z)]
    rename_i nz
    rw [calc_cell M A _ _ _ _ hr,M.price A hsu]
    rcases M.suffix A hsv t with ⟨p,hp,h⟩|⟨d,no⟩
    · rw [← h,T.distance_insert_admitted_dart_eq M.legal huv hsu ((permit M s u v hsv).mp nz) p hp]
    · rw [d,T.distance_insert_eq_of_no_admitted_route M.legal huv hr (fun h => no h.2.2)]
      exact min_eq_left (by omega)
  · have bad : ¬Reachable (T.graph H s) s u := by
      rintro ⟨p,hp⟩
      exact hsu (T.reachable_from_walk_start M.legal p hp p.end_mem_support)
    have d : read c (act c tabulate m) s.val s.val u.val = c.n+1 := by
      rcases M.suffix A (reachable_refl _ s) u with ⟨p,hp,_⟩|⟨d,_⟩
      · exact (bad ⟨p,hp.1⟩).elim
      exact d
    rw [T.distance_insert_eq_of_no_admitted_route M.legal huv hr (fun h => hsu h.1)]
    split
    · rw [price_read,M.price A hr]
    rw [calc_cell M A _ _ _ _ hr,d]
    exact min_eq_left (by omega)
end ShortcutRAM.Pre
