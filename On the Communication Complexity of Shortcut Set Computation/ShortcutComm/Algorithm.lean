import ShortcutComm.Chance
import ShortcutComm.Hops

/-! Algorithm 1 on the bounded-path DAG. For each fixed h the two public
draws are independent and uniform on subsets of the stated cardinalities. -/

namespace ShortcutComm
namespace Algorithm

open Cover Initial Connectors Protocol Sampling Hops Chance
noncomputable section

abbrev Coins (V : Type) := Finset V × Finset (List V)

variable {V : Type} [Fintype V] [DecidableEq V] {A B : Graph V} {Q : List (List V)}
  {D L h : ℕ} {ω : Coins V}

def space (D h : ℕ) (Q : List (List V)) : Finset (Coins V) :=
  samples Finset.univ D h ×ˢ samples Q.toFinset D h

theorem space_nonempty (D h : ℕ) (Q : List (List V)) : (space D h Q).Nonempty := by
  obtain ⟨r,hr⟩ := samples_nonempty (Finset.univ : Finset V) D h
  obtain ⟨s,hs⟩ := samples_nonempty Q.toFinset D h
  exact ⟨(r,s),Finset.mem_product.mpr ⟨hr,hs⟩⟩

def post (Q : List (List V)) (ω : Coins V) :
    Protocol (Graph V) (Graph V) (Edges V) :=
  (gather ω.2.toList).map fun t => H₀ Q ∪ edges t ω.1 ω.2.toList

def algorithm (V : Type) [Fintype V] [DecidableEq V] (D h : ℕ) :
    Public (Graph V) (Graph V) (List (List V)) (Coins V) (Edges V) :=
  ⟨pathCover V D, space D h, space_nonempty D h, post⟩

theorem sampled_sub (hm : ω ∈ space D h Q) {p : List V} (hp : p ∈ ω.2.toList) : p ∈ Q := by
  have hs := (sample_mem.mp (Finset.mem_product.mp hm).2).1
  exact List.mem_toFinset.mp (hs (Finset.mem_toList.mp hp))

theorem data (hc : Cover.Result (A ⊔ B) D ∅ Q) (hm : ω ∈ space D h Q) :
    Data (A ⊔ B) ω.2.toList ((gather ω.2.toList).out A B) := by
  apply gather_spec
  intro p hp
  exact edges_of_ordered (hc.paths p (sampled_sub hm hp)).chain

theorem sound (hg : DAG (A ⊔ B)) (hc : Cover.Result (A ⊔ B) D ∅ Q)
    (hm : ω ∈ space D h Q) : rel ((post Q ω).out A B) ≤ Ahead (A ⊔ B) := by
  rw [post,out_map,rel_union]
  exact sup_le (Initial.spec hg hc).1 (edges_sound (data hc hm).sound _ _)

def succeeds (A B : Graph V) (Q : List (List V)) (D : ℕ) (e : V × V) (ω : Coins V) : Prop :=
  Reach (A ⊔ B) e.1 e.2 → Within ((A ⊔ B) ⊔ rel ((post Q ω).out A B)) D e.1 e.2

theorem pair (hD : 8 ≤ D) (hg : DAG (A ⊔ B)) (hc : Cover.Result (A ⊔ B) D ∅ Q)
    (h : ℕ) (e : V × V) : Bound (space D h Q) (succeeds A B Q D e) 2 (2^h) := by
  by_cases hr : Reach (A ⊔ B) e.1 e.2
  · have hr' : Reach (base (A ⊔ B) Q) e.1 e.2 := hr.mono le_sup_left
    obtain ⟨k,f,hf⟩ := hr'.shortest
    by_cases hk : k ≤ D
    · apply sure
      intro ω _ _
      rw [post,out_map,rel_union,← sup_assoc]
      have hw := hf.pref (i := k) le_rfl
      rw [hf.finish] at hw
      exact (hw.within hk).mono le_sup_left
    · have hlong := Nat.lt_of_not_ge hk
      obtain ⟨hv,hp⟩ := sizes hg hc hD hf hlong
      have hrhit := Chance.hit Finset.univ (front f D) (D := D) (by omega)
        (Finset.subset_univ _) hv h
      have hphit := Chance.hit Q.toFinset (meets Q (back f k D)) (D := D) (by omega)
        (meets_sub _ _) (by omega) h
      refine ((hrhit.left _).and (hphit.right _)).mono ?_
      rintro ω hm ⟨⟨r,hrm,hfr⟩,⟨p,hpm,hbp⟩⟩ _
      rw [post,out_map,rel_union,← sup_assoc]
      exact shortcut hg hc hD hf hlong (data hc hm) hrm hfr (Finset.mem_toList.mpr hpm) hbp
  · exact sure (fun _ _ hr' => False.elim (hr hr')) _ _

/-- Lemma 8. At most 2n²/2^h of the public choices can fail, for each input. -/
theorem valid (hD : 8 ≤ D) (hg : DAG (A ⊔ B)) (hc : Cover.Result (A ⊔ B) D ∅ Q)
    (h : ℕ) : Bound (space D h Q)
    (fun ω => Valid (A ⊔ B) (rel ((post Q ω).out A B)) D)
    (Fintype.card V * Fintype.card V * 2) (2^h) := by
  have hb := forall_finite (succeeds A B Q D) (pair hD hg hc h)
  rw [Fintype.card_prod] at hb
  refine hb.mono ?_
  intro ω hm hpair
  exact ⟨fun x y he => (sound hg hc hm x y he).2, fun x y => hpair (x,y)⟩

theorem size_post (hg : DAG (A ⊔ B)) (hc : Cover.Result (A ⊔ B) D ∅ Q) (ω : Coins V) :
    ((post Q ω).out A B).card ≤ (depth V + 1) * Fintype.card V + ω.2.card * ω.1.card := by
  rw [post,out_map]
  apply le_trans (Finset.card_union_le _ _)
  apply Nat.add_le_add (Initial.spec hg hc).2.1
  rw [← Finset.length_toList ω.2]
  exact edges_card _ _ _

theorem cost_post (A B : Graph V) (Q : List (List V)) (ω : Coins V) :
    (post Q ω).cost A B ≤ ω.2.card * (16 * Fintype.card V * depth V) := by
  rw [post,cost_map,← Finset.length_toList ω.2]
  exact gather_bits _ _ _

theorem sample_sizes (hm : ω ∈ space D h Q) (hd : 1 ≤ D)
    (hn : D^2 ≤ Fintype.card V) (hq : Q.length * D ≤ 2 * Fintype.card V) :
    ω.1.card * D ≤ (32*h+1) * Fintype.card V ∧
    ω.2.card * D^2 ≤ (64*h+1) * Fintype.card V := by
  obtain ⟨hr,hp⟩ := Finset.mem_product.mp hm
  have hr' := (sample_mem.mp hr).2
  have hp' := (sample_mem.mp hp).2
  rw [Finset.card_univ] at hr'
  have hD : D ≤ Fintype.card V := le_trans (Nat.le_self_pow (by decide) D) hn
  constructor
  · rw [hr',Nat.add_mul _ 1,Nat.one_mul]
    exact le_trans (size_mul _ _ hd) (Nat.add_le_add_left hD _)
  · have hc := le_trans (Nat.mul_le_mul_right D (List.toFinset_card_le Q)) hq
    rw [hp',Nat.pow_two,← Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_right D (size_mul _ _ hd))
    calc
      _ = 32*h * (Q.toFinset.card*D) + D^2 := by ring
      _ ≤ 32*h * (2*Fintype.card V) + Fintype.card V :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hc) hn
      _ = _ := by ring


/-- The original public vertex bound is retained after reductions. -/
theorem cover_bits {n : ℕ} (hD : 1 ≤ D) (hn : D^3 ≤ n) (hl : L*D ≤ 2*n) :
    (12 * (n*D) + 2 + 2*n/D * (L+2)) * D^2 ≤ 22*n^2 := by
  have hd : D ≤ n := le_trans (Nat.le_self_pow (by decide) D) hn
  have hs : D^2 ≤ n := le_trans (Nat.pow_le_pow_right hD (by decide : 2 ≤ 3)) hn
  have h2 : D^2 ≤ n^2 := Nat.pow_le_pow_left hd 2
  have hq := Nat.div_mul_le_self (2*n) D
  have hk : (L+2)*D ≤ 4*n := by rw [Nat.add_mul]; omega
  calc
    _ = 12 * (n * D^3) + 2 * D^2 + (2*n/D * D) * ((L+2)*D) := by ring
    _ ≤ 12 * (n*n) + 2 * n^2 + (2*n) * (4*n) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn))
        (Nat.mul_le_mul_left _ h2)) (Nat.mul_le_mul hq hk)
    _ = _ := by ring

def edgeFactor (n h : ℕ) := (Nat.clog 2 (n+1) + 1) + (64*h+1) * (32*h+1)

def bitFactor (n h : ℕ) := (44 + (64*h+1)*16) * Nat.clog 2 (n+1)

theorem size_run (hD : 8 ≤ D) (hn : D^3 ≤ Fintype.card V)
    (hg : DAG (A ⊔ B)) (hc : Cover.Result (A ⊔ B) D ∅ Q)
    (hq : Q.length * D ≤ 2 * Fintype.card V) (hm : ω ∈ space D h Q) :
    ((post Q ω).out A B).card * D^3 ≤ edgeFactor (Fintype.card V) h * (Fintype.card V)^2 := by
  let n := Fintype.card V
  have hs : D^2 ≤ n := le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)) hn
  obtain ⟨hr,hp⟩ := sample_sizes hm (by omega) hs hq
  apply le_trans (Nat.mul_le_mul_right _ (size_post hg hc ω))
  calc
    _ = (depth V + 1)*n * D^3 + (ω.2.card * D^2) * (ω.1.card * D) := by
      unfold n; ring
    _ ≤ (depth V + 1)*n * n + ((64*h+1)*n) * ((32*h+1)*n) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hn) (Nat.mul_le_mul hp hr)
    _ = _ := by unfold n depth edgeFactor; ring

theorem bit_arithmetic {n h c m : ℕ}
    (hc : c * D^2 ≤ 22*n^2) (hm : m*D^2 ≤ (64*h+1)*n) :
    (c*(2*Nat.clog 2 (n+1)) + m*(16*n*Nat.clog 2 (n+1))) * D^2 ≤
      bitFactor n h * n^2 := by
  let b := Nat.clog 2 (n+1)
  calc
    _ = (c*D^2)*(2*b) + (m*D^2)*(16*n*b) := by unfold b; ring
    _ ≤ 22*n^2*(2*b) + (64*h+1)*n*(16*n*b) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_right _ hm)
    _ = _ := by unfold bitFactor b; ring

/-- Lemmas 8–11 composed. Soundness, total size and communication cost
hold for *every* coin outcome. Only the hop guarantee is probabilistic. -/
theorem bounded_dag (hD : 8 ≤ D) (hn : D^3 ≤ Fintype.card V)
    (hg : DAG (A ⊔ B)) (hs : Short (A ⊔ B) L) (hl : L*D ≤ 2*Fintype.card V) (h : ℕ) :
    let p := algorithm V D h
    (∀ ω ∈ p.coins A B,
      rel ((p.run ω).out A B) ≤ Ahead (A ⊔ B) ∧
      ((p.run ω).out A B).card * D^3 ≤ edgeFactor (Fintype.card V) h * (Fintype.card V)^2 ∧
      (p.run ω).cost A B * D^2 ≤ bitFactor (Fintype.card V) h * (Fintype.card V)^2) ∧
    Bound (p.coins A B) (fun ω => Valid (A ⊔ B) (rel ((p.run ω).out A B)) D)
      (Fintype.card V * Fintype.card V * 2) (2^h) := by
  have hd : D ≤ Fintype.card V := le_trans (Nat.le_self_pow (by decide) D) hn
  obtain ⟨hc,hq,hcst⟩ := pathCover_spec (by omega : 1 ≤ D) hd hg hs
  let Q := (pathCover V D).out A B
  simp only [Public.coins,Public.run_out,Public.run_cost,algorithm]
  refine ⟨?_,valid hD hg hc h⟩
  intro ω hm
  refine ⟨sound hg hc hm,size_run hD hn hg hc hq hm,?_⟩
  have hs' : D^2 ≤ Fintype.card V :=
    le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)) hn
  obtain ⟨_,hp⟩ := sample_sizes hm (by omega) hs' hq
  apply le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add hcst (cost_post A B Q ω)))
  exact bit_arithmetic (cover_bits (by omega) hn hl) hp

end
end Algorithm
end ShortcutComm
