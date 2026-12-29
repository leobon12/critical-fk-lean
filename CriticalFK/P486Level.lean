import CriticalFK.P486Fan

/-! P486: a change of the height in a triangle: in a triangle on the disk along the lines from the base to the opposite
corner, in a wedge along the lines from its corner. Near the base it is the identity. -/
noncomputable section
open Set Topology
namespace CriticalFK.P486
open ST1

structure Lev where
  f : ℝ → ℝ
  r : ℝ → ℝ
  q : ℝ → ℝ
  cf : Continuous f
  cr : Continuous r
  cq : Continuous q
  f0 : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ f y ∧ f y ≤ 1
  r0 : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ r y
  q0 : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ q y
  rf : ∀ y, 0 ≤ y → y ≤ 1 → r y * (1 - y) = 1 - f y
  qf : ∀ y, 0 ≤ y → y ≤ 1 → q y * y = f y

theorem coord (p : Triangle) : 0 ≤ p.val.1 ∧ 0 ≤ p.val.2 ∧ p.val.1 + p.val.2 ≤ 1 := p.2

namespace Lev
variable (L : Lev)

def trap (p : Triangle) : Triangle := ⟨(p.val.1 * L.r p.val.2, L.f p.val.2), by
  obtain ⟨h1, h2, h3⟩ := coord p
  have h4 := L.r0 p.val.2 h2 (by linarith)
  have h5 := L.rf p.val.2 h2 (by linarith)
  have h6 := L.f0 p.val.2 h2 (by linarith)
  refine ⟨mul_nonneg h1 h4, h6.1, ?_⟩
  change p.val.1 * L.r p.val.2 + L.f p.val.2 ≤ 1
  nlinarith⟩
def wedge (p : Triangle) : Triangle := ⟨(p.val.1 * L.q (p.val.1 + p.val.2), p.val.2 * L.q (p.val.1 + p.val.2)), by
  obtain ⟨h1, h2, h3⟩ := coord p
  have h4 := L.q0 (p.val.1 + p.val.2) (by linarith) h3
  have h5 := L.qf (p.val.1 + p.val.2) (by linarith) h3
  have h6 := L.f0 (p.val.1 + p.val.2) (by linarith) h3
  refine ⟨mul_nonneg h1 h4, mul_nonneg h2 h4, ?_⟩
  change p.val.1 * L.q (p.val.1 + p.val.2) + p.val.2 * L.q (p.val.1 + p.val.2) ≤ 1
  nlinarith⟩
def map (o : Bool) : Triangle → Triangle := if o then L.trap else L.wedge

theorem map_cont (o : Bool) : Continuous (L.map o) := by
  have := L.cf; have := L.cr; have := L.cq
  cases o
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Continuous.subtype_mk (by fun_prop) _

theorem wedge_sum (p : Triangle) : (L.wedge p).val.1 + (L.wedge p).val.2 = L.f (p.val.1 + p.val.2) := by
  obtain ⟨h1, h2, h3⟩ := coord p
  rw [← L.qf (p.val.1 + p.val.2) (by linarith) h3]
  change p.val.1 * L.q (p.val.1 + p.val.2) + p.val.2 * L.q (p.val.1 + p.val.2) = _
  ring

theorem map_side (o : Bool) (p : Triangle) (i : Fin 3) (h : barycentric p i = 0) : barycentric (L.map o p) i = 0 := by
  obtain ⟨h1, h2, h3⟩ := coord p
  have hz := L.qf 0 le_rfl zero_le_one
  have hu := L.rf 1 zero_le_one le_rfl
  cases o
  · fin_cases i
    · have h4 : 1 - p.val.1 - p.val.2 = 0 := h
      have h5 := L.wedge_sum p
      rw [show p.val.1 + p.val.2 = 1 by linarith] at h5
      change 1 - (L.wedge p).val.1 - (L.wedge p).val.2 = 0
      linarith
    · have h4 : p.val.1 = 0 := h
      change p.val.1 * _ = 0; rw [h4, zero_mul]
    · have h4 : p.val.2 = 0 := h
      change p.val.2 * _ = 0; rw [h4, zero_mul]
  · fin_cases i
    · have h4 : 1 - p.val.1 - p.val.2 = 0 := h
      have h5 := L.rf p.val.2 h2 (by linarith)
      change 1 - p.val.1 * L.r p.val.2 - L.f p.val.2 = 0
      rw [show p.val.1 = 1 - p.val.2 by linarith]; linarith
    · have h4 : p.val.1 = 0 := h
      change p.val.1 * _ = 0; rw [h4, zero_mul]
    · have h4 : p.val.2 = 0 := h
      change L.f p.val.2 = 0; rw [h4]; linarith

theorem map_link (p : Triangle) (h : p.val.1 = 0) (o o' : Bool) : L.map o p = L.map o' p := by
  obtain ⟨h1, h2, h3⟩ := coord p
  have key : L.trap p = L.wedge p := Subtype.ext (Prod.ext
    (by change p.val.1 * _ = p.val.1 * _; rw [h, zero_mul, zero_mul])
    (by change L.f p.val.2 = p.val.2 * L.q (p.val.1 + p.val.2); rw [h, zero_add, mul_comm, L.qf _ h2 (by linarith)]))
  cases o <;> cases o' <;> first | rfl | exact key | exact key.symm

theorem map_inv (L' : Lev) (h : ∀ y, 0 ≤ y → y ≤ 1 → L'.f (L.f y) = y) (o : Bool) (p : Triangle) : L'.map o (L.map o p) = p := by
  obtain ⟨h1, h2, h3⟩ := coord p
  cases o
  · change L'.wedge (L.wedge p) = p
    have h4 := L.wedge_sum p
    by_cases h0 : p.val.1 + p.val.2 = 0
    · have e1 : p.val.1 = 0 := by linarith
      have e2 : p.val.2 = 0 := by linarith
      exact Subtype.ext (Prod.ext (by change p.val.1 * _ * _ = _; rw [e1]; ring) (by change p.val.2 * _ * _ = _; rw [e2]; ring))
    · have h5 := L.f0 (p.val.1 + p.val.2) (by linarith) h3
      have h6 := L.qf (p.val.1 + p.val.2) (by linarith) h3
      have h7 := L'.qf _ h5.1 h5.2
      rw [h _ (by linarith) h3] at h7
      have h8 : L.q (p.val.1 + p.val.2) * L'.q (L.f (p.val.1 + p.val.2)) = 1 := by
        apply mul_right_cancel₀ h0
        rw [← h6] at h7 ⊢; linarith
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change p.val.1 * L.q (p.val.1 + p.val.2) * L'.q ((L.wedge p).val.1 + (L.wedge p).val.2) = _
        rw [h4, mul_assoc, h8, mul_one]
      · change p.val.2 * L.q (p.val.1 + p.val.2) * L'.q ((L.wedge p).val.1 + (L.wedge p).val.2) = _
        rw [h4, mul_assoc, h8, mul_one]
  · have h5 := L.f0 p.val.2 h2 (by linarith)
    have h6 := L.rf p.val.2 h2 (by linarith)
    have h7 := L'.rf _ h5.1 h5.2
    rw [h _ h2 (by linarith)] at h7
    refine Subtype.ext (Prod.ext ?_ (h _ h2 (by linarith)))
    change p.val.1 * L.r p.val.2 * L'.r (L.f p.val.2) = p.val.1
    by_cases h0 : p.val.2 = 1
    · rw [show p.val.1 = 0 by linarith]; ring
    · have h9 : 1 - p.val.2 ≠ 0 := fun h => h0 (by linarith)
      have h8 : L.r p.val.2 * L'.r (L.f p.val.2) = 1 := by
        apply mul_right_cancel₀ h9
        rw [← h6] at h7; linarith
      rw [mul_assoc, h8, mul_one]
end Lev

def ph (y : ℝ) : ℝ := y + 3/2 * max 0 (y - 1/9) - 2 * max 0 (y - 1/3)
def ps (u : ℝ) : ℝ := u - 3/5 * max 0 (u - 1/9) + 8/5 * max 0 (u - 2/3)

theorem ph_cases (y : ℝ) : (y ≤ 1/9 ∧ ph y = y) ∨ (1/9 ≤ y ∧ y ≤ 1/3 ∧ ph y = 1/9 + 5/2 * (y - 1/9)) ∨ (1/3 ≤ y ∧ ph y = 1 - (1 - y)/2) := by
  unfold ph
  rcases le_total y (1/9) with h | h
  · left; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; exact ⟨h, by ring⟩
  · rcases le_total y (1/3) with h' | h'
    · right; left; rw [max_eq_right (by linarith), max_eq_left (by linarith)]; exact ⟨h, h', by ring⟩
    · right; right; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; exact ⟨h', by ring⟩
theorem ps_cases (y : ℝ) : (y ≤ 1/9 ∧ ps y = y) ∨ (1/9 ≤ y ∧ y ≤ 2/3 ∧ ps y = 1/9 + 2/5 * (y - 1/9)) ∨ (2/3 ≤ y ∧ ps y = 1 - 2 * (1 - y)) := by
  unfold ps
  rcases le_total y (1/9) with h | h
  · left; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; exact ⟨h, by ring⟩
  · rcases le_total y (2/3) with h' | h'
    · right; left; rw [max_eq_right (by linarith), max_eq_left (by linarith)]; exact ⟨h, h', by ring⟩
    · right; right; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; exact ⟨h', by ring⟩

theorem ps_ph (y : ℝ) : ps (ph y) = y := by
  rcases ph_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rcases ps_cases (ph y) with ⟨k, e'⟩ | ⟨k, k', e'⟩ | ⟨k, e'⟩ <;>
    rw [e'] <;> rw [e] at * <;> linarith
theorem ph_ps (y : ℝ) : ph (ps y) = y := by
  rcases ps_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rcases ph_cases (ps y) with ⟨k, e'⟩ | ⟨k, k', e'⟩ | ⟨k, e'⟩ <;>
    rw [e'] <;> rw [e] at * <;> linarith

/-- A height function which is the identity near 0 and affine from `c` on. -/
def mkLev (f : ℝ → ℝ) (hf : Continuous f) (c m : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (h1 : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ f y ∧ f y ≤ 1) (h2 : ∀ y, y ≤ 1/9 → f y = y) (h3 : ∀ y, c ≤ y → f y = 1 - m * (1 - y)) : Lev where
  f := f
  r y := (1 - f (min y c)) / (1 - min y c)
  q y := f (max y (1/9)) / max y (1/9)
  cf := hf
  cr := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun y => ?_
    have := min_le_right y c; linarith
  cq := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun y => ?_
    have := le_max_right y (1/9 : ℝ); linarith
  f0 := h1
  r0 y hy hy1 := by
    have h4 := min_le_right y c
    have h5 : 0 ≤ min y c := le_min hy hc.le
    exact div_nonneg (by linarith [(h1 _ h5 (by linarith)).2]) (by linarith)
  q0 y hy hy1 := by
    have h4 := le_max_right y (1/9 : ℝ)
    have h5 : max y (1/9 : ℝ) ≤ 1 := max_le hy1 (by norm_num)
    exact div_nonneg (h1 _ (by linarith) h5).1 (by linarith)
  rf y hy hy1 := by
    rcases le_total y c with h | h
    · rw [min_eq_left h, div_mul_cancel₀]; linarith
    · rw [min_eq_right h, h3 c le_rfl, h3 y h, show (1 - (1 - m * (1 - c))) = m * (1 - c) by ring, mul_div_cancel_right₀]
      · ring
      · linarith
  qf y hy hy1 := by
    rcases le_total y (1/9) with h | h
    · rw [max_eq_right h, h2 _ le_rfl, h2 _ h, div_self (by norm_num), one_mul]
    · rw [max_eq_left h, div_mul_cancel₀]; linarith

def phL : Lev := mkLev ph (by unfold ph; fun_prop) (1/3) (1/2) (by norm_num) (by norm_num)
  (fun y h0 h1 => by rcases ph_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] <;> constructor <;> linarith)
  (fun y h => by rcases ph_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] <;> linarith)
  (fun y h => by rcases ph_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] <;> linarith)
def psL : Lev := mkLev ps (by unfold ps; fun_prop) (2/3) 2 (by norm_num) (by norm_num)
  (fun y h0 h1 => by rcases ps_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] <;> constructor <;> linarith)
  (fun y h => by rcases ps_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] <;> linarith)
  (fun y h => by rcases ps_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] <;> linarith)

/-- The height change for the colour `s` and its inverse. -/
def th (s o : Bool) (p : Triangle) : Triangle := if s then phL.map o p else p
def thi (s o : Bool) (p : Triangle) : Triangle := if s then psL.map o p else p

theorem thi_th (s o : Bool) (p : Triangle) : thi s o (th s o p) = p := by
  cases s
  · rfl
  · exact phL.map_inv psL (fun y _ _ => ps_ph y) o p
theorem th_thi (s o : Bool) (p : Triangle) : th s o (thi s o p) = p := by
  cases s
  · rfl
  · exact psL.map_inv phL (fun y _ _ => ph_ps y) o p
theorem th_cont (s o : Bool) : Continuous (th s o) := by
  cases s
  · exact continuous_id
  · exact phL.map_cont o
theorem th_side (s o : Bool) (p : Triangle) (i : Fin 3) (h : barycentric p i = 0) : barycentric (th s o p) i = 0 := by
  cases s
  · exact h
  · exact phL.map_side o p i h
theorem thi_side (s o : Bool) (p : Triangle) (i : Fin 3) (h : barycentric p i = 0) : barycentric (thi s o p) i = 0 := by
  cases s
  · exact h
  · exact psL.map_side o p i h
theorem th_link (s : Bool) (p : Triangle) (h : p.val.1 = 0) (o o' : Bool) : th s o p = th s o' p := by
  cases s
  · rfl
  · exact phL.map_link p h o o'
theorem thi_link (s : Bool) (p : Triangle) (h : p.val.1 = 0) (o o' : Bool) : thi s o p = thi s o' p := by
  cases s
  · rfl
  · exact psL.map_link p h o o'

/-- The height of a point over the disk. -/
def ht (o : Bool) (p : Triangle) : ℝ := if o then p.val.2 else p.val.1 + p.val.2
theorem ht_th (s o : Bool) (p : Triangle) : ht o (th s o p) = if s then ph (ht o p) else ht o p := by
  cases s
  · rfl
  · cases o
    · exact phL.wedge_sum p
    · rfl

/-- Near the disk nothing is changed. -/
theorem th_low (s : Bool) (p : Triangle) (h : p.val.2 ≤ 1/9) : th s true p = p := by
  cases s
  · rfl
  · have h0 := (coord p).2.1
    have e : ∀ y, y ≤ 1/9 → ph y = y := fun y h => by
      rcases ph_cases y with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] <;> linarith
    refine Subtype.ext (Prod.ext ?_ (e _ h))
    change p.val.1 * ((1 - ph (min p.val.2 (1/3))) / (1 - min p.val.2 (1/3))) = p.val.1
    rw [min_eq_left (by linarith), e _ h, div_self (by linarith), mul_one]

end CriticalFK.P486
