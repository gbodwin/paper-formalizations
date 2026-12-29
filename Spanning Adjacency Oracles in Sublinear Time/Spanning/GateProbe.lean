import Spanning.GateSplit
import Spanning.Lower

/-! PDF p. 14. Use the largest, previously isolated label as the hub.
Every fixed set of gates gives a legal ordering of the augmented lists.
Query trees on this ordering have exact, depth-preserving simulations. -/
namespace Spanning.Gates
open Finset Lower
variable {n : ℕ}
local notation "V" => Vertex (n+1)
local notation "hub" => Fin.last n

theorem before_hub {v : V} (h : v ≠ hub) : v < hub :=
  lt_of_le_of_ne (Fin.le_last _) h

theorem star_key (S : Finset V) (x y : V) :
    key x y ∈ star hub S ↔ (x ∈ S ∧ y = hub) ∨ (y ∈ S ∧ x = hub) := by
  constructor
  · intro h
    obtain ⟨v,hv,e⟩ := mem_image.mp h
    rcases le_total x y with a|a
    · simp only [key,min_eq_left a,max_eq_right a,Prod.mk.injEq] at e
      exact .inl ⟨e.1 ▸ hv,e.2.symm⟩
    · simp only [key,min_eq_right a,max_eq_left a,Prod.mk.injEq] at e
      exact .inr ⟨e.1 ▸ hv,e.2.symm⟩
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · simpa only [star,key,min_eq_left (Fin.le_last x),max_eq_right (Fin.le_last x)]
        using (mem_image_of_mem (fun v => (v,hub)) h)
    · rw [key_swap]
      simpa only [star,key,min_eq_left (Fin.le_last y),max_eq_right (Fin.le_last y)]
        using (mem_image_of_mem (fun v => (v,hub)) h)

theorem old_edge {I : Input (n+1)} (fr : Fresh I.graph hub) (x y : V)
    (e : key x y ∈ I.graph) : x ≠ hub ∧ y ≠ hub := by
  have a := fr _ e
  rcases le_total x y with b|b
  · simpa [key,min_eq_left b,max_eq_right b] using a
  · simpa [key,min_eq_right b,max_eq_left b] using a.symm

noncomputable def augment (I : Input (n+1)) (S : Finset V)
    (fr : Fresh I.graph hub) (out : hub ∉ S) : Input (n+1) where
  graph := attach I.graph hub S
  simple := by
    intro e he
    rcases mem_union.mp he with a|a
    · exact I.simple _ a
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    exact before_hub (fun h => out (h ▸ hx))
  neighbors := fun x => if x = hub then S.toList
    else if x ∈ S then hub :: I.neighbors x else I.neighbors x
  unique := by
    intro x
    split
    · exact nodup_toList _
    split
    · exact List.nodup_cons.mpr ⟨fun h =>
        (old_edge fr x hub ((I.exactList x hub).mp h)).2 rfl,I.unique x⟩
    · exact I.unique x
  exactList := by
    intro x y
    rw [attach,mem_union,star_key S]
    by_cases a : x = hub
    · subst x
      have h : key hub y ∉ I.graph := fun e => (old_edge fr hub y e).1 rfl
      simp [h,out]
    by_cases b : x ∈ S
    · simp [a,b,I.exactList,or_comm]
    · simp [a,b,I.exactList]

/-- Locally known answers use a padded probe of the isolated label.
The transformed probe does not inspect the hidden component. -/
noncomputable def emu (S : Finset V) : Probe (n+1) → Probe (n+1) × (ℕ → ℕ)
  | .degree x =>
    if x = hub then (.degree hub,fun _ => S.card)
    else if x ∈ S then (.degree x,Nat.succ) else (.degree x,id)
  | .entry x j =>
    if x = hub then (.degree hub,fun _ => (S.toList[j]?.map Fin.val).getD (n+1))
    else if x ∈ S then
      match j with
      | 0 => (.degree hub,fun _ => n)
      | k+1 => (.entry x k,id)
    else (.entry x j,id)
  | .matrix x y =>
    if key x y ∈ star hub S then (.degree hub,fun _ => 1) else (.matrix x y,id)

theorem emulate (I : Input (n+1)) (S : Finset V) (fr : Fresh I.graph hub) (out : hub ∉ S)
    (p : Probe (n+1)) :
    (emu S p).2 (I.reply (emu S p).1) = (augment I S fr out).reply p := by
  cases p with
  | degree x =>
    by_cases a : x = hub <;> by_cases b : x ∈ S <;>
      simp [emu,Input.reply,Input.degree,augment,a,b]
  | entry x j =>
    by_cases a : x = hub
    · simp [emu,Input.reply,Input.entry,augment,a]
    by_cases b : x ∈ S
    · cases j <;> simp [emu,Input.reply,Input.entry,augment,a,b]
    · simp [emu,Input.reply,Input.entry,augment,a,b]
  | matrix x y =>
    by_cases a : key x y ∈ star hub S <;>
      simp [emu,Input.reply,Input.adj,augment,attach,a]

variable {A B : Type} {d p q k : ℕ}
noncomputable def simulate (S : Finset V) (f : A → B) :
    {d : ℕ} → Tree (n+1) A d → Tree (n+1) B d
  | _,.done a => .done (f a)
  | _,.call a next => .call (emu S a).1 (fun r => simulate S f (next ((emu S a).2 r)))

theorem simulation (I : Input (n+1)) (S : Finset V) (fr : Fresh I.graph hub)
    (out : hub ∉ S) (f : A → B) (T : Tree (n+1) A d) :
    (simulate S f T).run I =
      let z := T.run (augment I S fr out)
      (f z.1,z.2) := by
  induction T with
  | done => rfl
  | call a g ih => simp only [simulate,Tree.run,emulate I S fr out,ih]

noncomputable def strip (S : Finset V) (T : Program (n+1) p q) : Program (n+1) p q :=
  simulate S (fun (r : V → V → Tree (n+1) Bool q) x y => if x = hub ∨ y = hub then .done false
    else simulate S id (r x y)) T

theorem strip_correct {I : Input (n+1)} {S : Finset V}
    (fr : Fresh I.graph hub) (out : hub ∉ S) (sep : Separate I.graph S)
    (cov : Covers I.graph hub S) (T : Program (n+1) p q)
    (ok : Correct (augment I S fr out) T k false) :
    Correct I (strip S T) k false := by
  obtain ⟨H,sp,size,ans⟩ := ok
  have sub : H ⊆ attach I.graph hub S := sp.1
  refine ⟨I.graph ∩ H,restrict fr sep cov sp,(card_le_card inter_subset_right).trans size,?_⟩
  intro x y _
  unfold respond strip
  rw [simulation I S fr out]
  dsimp only
  split
  · rename_i h
    have g : key x y ∉ I.graph := fun he =>
      h.elim (old_edge fr x y he).1 (old_edge fr x y he).2
    simp [Tree.run,g]
  · rename_i h
    rw [simulation I S fr out]
    change respond (augment I S fr out) T x y = true ↔ _
    rw [ans x y (by simp),mem_inter]
    refine ⟨fun e => ⟨?_,e⟩,And.right⟩
    rcases mem_union.mp (sub e) with g|g
    · exact g
    rcases (star_key S x y).mp g with a|a
    · exact (h (.inr a.2)).elim
    · exact (h (.inl a.2)).elim

/-- Pointwise in the gates, including gate locations supplied to the
decoder. Any independent law of gate choices is a mixture of these
simulations. No multiplication of either adaptive probe budget. -/
noncomputable def removeHub (S : Finset V) (P : Scheme (n+1) p q) :
    Scheme (n+1) p q := ⟨P.Seed,P.coins,P.live,fun i => strip S (P.program i)⟩

theorem hub_transfer {I : Input (n+1)} {S : Finset V}
    (fr : Fresh I.graph hub) (out : hub ∉ S) (sep : Separate I.graph S)
    (cov : Covers I.graph hub S) (P : Scheme (n+1) p q) :
    (wins P (augment I S fr out) k false).card ≤
      (wins (removeHub S P) I k false).card := by
  classical
  apply card_le_card
  intro i hi
  obtain ⟨m,good⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨m,strip_correct fr out sep cov _ good⟩

end Spanning.Gates
