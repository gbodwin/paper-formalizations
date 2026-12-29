import PolynomialVFT.Minimize
namespace PolynomialVFT.Conditional

variable {q n D L : ℕ}

def fresh (n : ℕ) : Table := (List.range n).flatMap fun x =>
  (List.range n).map fun y => ⟨x,y,if x = y then 0 else 1⟩

def valid (n : ℕ) (t : Table) := ∀ c ∈ t, c.x < n ∧ c.y < n ∧ (c.x = c.y → c.mass = 0)

def raise (D : ℕ) (w : Row q) (c : Cell) : Cell :=
  ⟨c.x,c.y,if raw w c.x = raw w c.y then (1+D)*c.mass else c.mass⟩

/-- Inspect each record once and multiply the colliding weights. -/
def update (D : ℕ) (w : Row q) : Table → Table × ℕ
  | [] => ([],0)
  | c::t =>
    let u := update D w t
    (raise D w c :: u.1,u.2 + 1)

theorem fresh_spec (n : ℕ) :
    valid n (fresh n) ∧ (fresh n).length = n^2 ∧ total (fresh n) ≤ n^2 ∧
    ∀ x y, x < n → y < n → x ≠ y → (⟨x,y,1⟩ : Cell) ∈ fresh n := by
  have size : (fresh n).length = n^2 := by
    simp [fresh,List.length_flatMap,pow_two]
  have hv (c : Cell) (hc : c ∈ fresh n) : c.x < n ∧ c.y < n ∧
      c.mass = if c.x = c.y then 0 else 1 := by
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact ⟨List.mem_range.mp hx,List.mem_range.mp hy,rfl⟩
  refine ⟨fun c hc => ⟨(hv c hc).1,(hv c hc).2.1,fun e => by rw [(hv c hc).2.2,ite_eq_left e]⟩,
    size,?_,?_⟩
  · have small (t : Table) (h : ∀ c ∈ t, c.mass ≤ 1) : total t ≤ t.length := by
      induction t with
      | nil => exact le_rfl
      | cons c t ih =>
        have hh := h c List.mem_cons_self
        have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
        rw [total,List.length_cons]
        omega
    apply le_trans _ size.le
    apply small
    intro c hc
    rw [(hv c hc).2.2]
    split <;> omega
  · intro x y hx hy he
    exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,
      List.mem_map.mpr ⟨y,List.mem_range.mpr hy,by simp [he]⟩⟩

theorem update_spec (D : ℕ) (w : Row q) (t : Table) :
    (update D w t).1 = t.map (raise D w) ∧ (update D w t).2 = t.length := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | cons c t ih => simp [update,ih]

theorem retained (D : ℕ) (w : Row q) {t : Table} (hv : valid n t) :
    valid n (update D w t).1 := by
  rw [(update_spec _ _ _).1]
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1,h2,h3⟩ := hv z hz
  refine ⟨h1,h2,fun e => ?_⟩
  simp [raise,h3 e]

theorem init_le {t : Table} (hv : valid n t) :
    (score ([] : Row q) t).1 ≤ total t := by
  induction t with
  | nil => exact le_rfl
  | cons c t ih =>
    have hh := (hv c List.mem_cons_self).2.2
    rw [score,total]
    apply Nat.add_le_add _ (ih (fun z hz => hv z (List.mem_cons_of_mem _ hz)))
    by_cases he : c.x = c.y
    · simp [hh he]
    · simpa only [mul_one] using Nat.mul_le_mul_left c.mass (initial (q := q) he)

theorem identity [NeZero q] (D : ℕ) (w : Row q) (hn : n ≤ q*2^w.length) {t : Table} (hv : valid n t) :
    q * total (update D w t).1 = q * total t + D * (score w t).1 := by
  induction t with
  | nil => simp [update,total,score]
  | cons c t ih =>
    have hh := hv c List.mem_cons_self
    have hi := ih (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    simp only [update,total,score,raise,final_signal w hn hh.1 hh.2.1]
    split <;> nlinarith only [hi]

theorem step [NeZero q] (D : ℕ) {t : Table} (hv : valid n t) (hn : n ≤ q*2^L) :
    q*total (update D (build q t L).1 t).1 ≤ (q+D)*total t := by
  obtain ⟨hl,_,hs⟩ := build_spec (q := q) t L
  rw [identity D _ (by rwa [hl]) hv,add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hs.trans (init_le hv))) _

theorem cell_le {t : Table} {c : Cell} (h : c ∈ t) : c.mass ≤ total t := by
  induction t with
  | nil => simp at h
  | cons z t ih =>
    rw [total]
    rcases List.mem_cons.mp h with he|ht
    · rw [he];omega
    · exact (ih ht).trans (by omega)

/-- Only pairs in distinct quotient blocks need to be tracked. -/
def active (q n : ℕ) := (fresh n).filter fun c => c.x/q != c.y/q

theorem active_spec (q n : ℕ) : valid n (active q n) ∧
    total (active q n) ≤ n^2 ∧ (active q n).length ≤ n^2 ∧
    ∀ x y, x < n → y < n → x/q ≠ y/q → (⟨x,y,1⟩ : Cell) ∈ active q n := by
  obtain ⟨hv,hs,ht,hh⟩ := fresh_spec n
  refine ⟨fun c hc => hv c (List.mem_filter.mp hc).1,?_,(List.length_filter_le _ _).trans hs.le,?_⟩
  · have hfilter (l : Table) (p : Cell → Bool) : total (l.filter p) ≤ total l := by
      induction l with
      | nil => exact le_rfl
      | cons c t ih =>
        rw [List.filter_cons,total]
        split
        · rw [total]; omega
        · omega
    exact (hfilter _ _).trans ht
  · intro x y hx hy he
    exact List.mem_filter.mpr ⟨hh x y hx hy (by rintro rfl; contradiction),by simpa using he⟩

end PolynomialVFT.Conditional
