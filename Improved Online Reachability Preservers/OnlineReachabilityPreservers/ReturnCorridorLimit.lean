import OnlineReachabilityPreservers.ReturnCorridorSearch
import OnlineReachabilityPreservers.ReturnCorridorExample

/-! Exhaustive verification of separation on the unsplit family.
The search even allows the outside routes to intersect one another. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Corridor.Example
open SourceAudit
local notation "Before" => SourceAudit.BeforeIn
local instance decidableFixedBefore (i : I) (x y : V) : Decidable (Before rows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private def outside (R P : I) := (allowed R).filter (fun i => decide (i ≠ P))

private def test : Bool :=
  (List.finRange 14).all fun R =>
    (rows R).all fun a =>
      (rows R).all fun b =>
        !(decide (Before rows R a b)) || (allowed R).all fun P =>
          (rows P).all fun u =>
            !(rainbowSearch rows 4 (outside R P) a u) || (rows P).all fun z =>
              !(rainbowSearch rows 4 (outside R P) z b) || (rows P).all fun s =>
                !(rainbowSearch rows 5 (allowed P) u s) || (rows P).all fun t =>
                  !(rainbowSearch rows 5 (allowed P) t z) || decide (Before rows P t s)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem tested : test = true := by decide +kernel

private theorem avoid {P j : I} (ne : j ≠ P) : j ∈ allowed P :=
  List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ne⟩

private theorem skip {R P j : I} (r : R ≠ j) (p : P ≠ j) : j ∈ outside R P :=
  List.mem_filter.mpr ⟨avoid r.symm,decide_eq_true p.symm⟩

/-- Radius-five separation alone does not validate splitting at width two. -/
theorem separated : Separated rows 5 16 := by
  intro R P a b u z s t A B X Y river first last distinct hu hz hs ht
    left nx ox lx right ny oy ly budget
  obtain ⟨off,nd⟩ := List.nodup_cons.mp distinct
  obtain ⟨na,tail',apart⟩ := List.nodup_append.mp nd
  obtain ⟨miss,nb⟩ := List.nodup_cons.mp tail'
  simp only [List.mem_append,List.mem_cons,not_or] at off
  have ra := first.search (n := 4) (labels := outside R P) na
    (fun j m => skip (fun e => off.1 (e ▸ m)) (apart j m P (by simp)).symm) (by omega)
  have rb := last.search (n := 4) (labels := outside R P) nb
    (fun j m => skip (fun e => off.2.2 (e ▸ m)) (fun e => miss (e ▸ m))) (by omega)
  have rx := left.search (labels := allowed P) nx (fun j m => avoid fun e => ox (e ▸ m)) lx
  have ry := right.search (labels := allowed P) ny (fun j m => avoid fun e => oy (e ▸ m)) ly
  have ok := tested
  simp only [test,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  have cases := ok R (List.mem_finRange _) a river.1 b river.2.1
  have next := cases.resolve_left (by rw [decide_eq_true river]; decide)
  have k := (next P (avoid (Ne.symm off.2.1)) u hu).resolve_left (by rw [ra]; decide)
  have l := (k z hz).resolve_left (by rw [rb]; decide)
  have m := (l s hs).resolve_left (by rw [rx]; decide)
  exact of_decide_eq_true ((m t ht).resolve_left (by rw [ry]; decide))

end OnlineReachabilityPreservers.Detour.Corridor.Example
