import CriticalFK.P1030Law
import CriticalFK.P1030Match

/-! P1030: `P981.Gap2`, the positive cuts after a fork correspond to the positive cuts of the child. -/

set_option autoImplicit false

open CriticalFK CriticalFK.P1030 CriticalFK.P933 in
/-- The only hypothesis is the named statement `S44.Q13_fresh`: it makes the exploration of the child regular. -/
theorem CriticalFK.P1030.Gap2_of (hf : CriticalFK.S44.Q13_fresh) : CriticalFK.P981.Gap2 := by
  intro H h z hz c a u hu huz
  filter_upwards [ae_parent H h hz c, ae_redirect H h hz c a u hu huz, ae_child H hf h hz c a u] with w h1 h2 h3
  intro t _ D s
  have hm := child_marks D h1.1 h1.2.1 h2.1 h2.2.1
  have hneg : D.raw.positive = false := by
    have := D.negative
    rw [D.pinched] at this; exact this
  have h4 := h3 D.index D.raw D.raw_eq hneg
  dsimp only at h4
  rw [← D.pinched, D.time_eq] at h4
  exact match_of D h1.1 h1.2.1 h2.1 h2.2.1 h2.2.2 (h4 hm).1 (h4 hm).2 s
