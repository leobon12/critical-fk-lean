import CriticalFK.P2063Main
import CriticalFK.P1311Supply

/-! P2063: balanced slices of the rings of the root caller (`Coupled.Slices`): they follow at once from the event `P1311.SlicedUpTo`, which
`P660.placed` can carry (`slices_of`), and they give the ring clause of `S48.JumpNear` (`balanced_of`). -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2063
open I01 P579 P1491 P2011 S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}

/-- In every ring which the root caller of one side meets, the number of inner triangles over a set of consecutive outer ones is the number of
these outer ones, up to a small part of the scale. -/
def Coupled.Slices (S : Coupled Φ q) (red : Bool) : Prop := ∀ ε > 0, ∀ᶠ j in atTop, ∀ c, IsRoot (S.x j) red c → ∀ (u : ℕ) (s : F14.Side) (runs : List ℕ),
  (callerSteps (S.x j).2.1 c)[u]? = some (F14.Step.face s runs) → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length →
    |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < ε * S.P j

/-- **From the event of the coupling.** -/
theorem slices_of (S : Coupled Φ q) (h : ∀ ε > 0, ∀ᶠ j in atTop, P1311.SlicedUpTo ε (S.P j) (S.x j)) (red : Bool) : S.Slices red := by
  intro ε hε
  let o : Option S12.Address := some (sideAddress red [])
  obtain ⟨η, hη, h1⟩ := exists_between (show 0 < min ε (1 / ((Encodable.encode o : ℝ) + 1)) by positivity)
  obtain ⟨h2, h3⟩ := lt_min_iff.1 h1
  filter_upwards [h η hη] with j ⟨ε', k1, k2, k3⟩ c hc u s runs hs lo hi hl hh
  have h4 : (Encodable.encode o : ℝ) < 1 / ε' := by
    rw [lt_div_iff₀ (by positivity)] at h3
    rw [lt_div_iff₀ k1]
    nlinarith [show (0:ℝ) ≤ Encodable.encode o from Nat.cast_nonneg _]
  unfold callerSteps at hs
  rw [List.getElem?_map] at hs
  obtain ⟨ev, he, hs⟩ := Option.map_eq_some_iff.1 hs
  have h5 : ev ∈ requestTrace (S.x j) (sideAddress red []) := by
    have : requestTrace (S.x j) (sideAddress red []) = callerTrace (S.x j).2.1 c := by
      unfold requestTrace; rw [show finiteCaller (S.x j) (sideAddress red []) = some c from hc]; rfl
    rw [this]; exact List.mem_of_getElem? he
  have h6 := k3 o h4 ev h5 s runs hs lo hi hl hh
  exact h6.trans_le (mul_le_mul_of_nonneg_right (k2.trans h2.le) (S.pos j).le)

/-- **The ring of a matched step is balanced.** -/
theorem balanced_of (S : Coupled Φ q) (red : Bool) (hN : Nice Φ q) (hS : S.Slices red) {i : ℕ} {c' : S05.PinchDisk S05.D}
    (hc : (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c') {σ : ℕ → ℕ} (hσ : S.StepAt red i c' σ) : S.Balanced red σ := by
  intro ε hε
  obtain ⟨a, -, hJ⟩ := P489.exists_isJ (hN.step red []) hc
  set g := |S07.sideJump (stepOf Φ q red).path a c'.time| with hg
  have hg0 : 0 < g := abs_pos.2 hJ.jump.2.2
  -- the perimeter of the root is of the order of the scale
  have hper : ∀ᶠ j in atTop, ∀ c, IsRoot (S.x j) red c → q.1 / 2 * S.P j < c.disk.filling.1 := by
    filter_upwards [(S.run.placed (q.1 / 2) (half_pos S.run.pos)).2 red []] with j ⟨d, h1, h2⟩ c hc
    obtain rfl : d = c := Option.some.inj (h1.symm.trans hc)
    have h3 := (abs_lt.1 h2.1).1
    rw [show Φ.size (q.2 red) [] = 1 from rfl, mul_one] at h3
    rw [← lt_div_iff₀ (S.pos j)]; linarith
  filter_upwards [hσ (g / 2) (half_pos hg0), hS (ε * (q.1 / 2 * (g / 2))) (by have := S.run.pos; positivity), hper,
    (S.scale.const_mul_atTop (half_pos S.run.pos)).eventually_gt_atTop (4 / g)] with j h1 h2 h3 h9 c hc s runs hs
  obtain ⟨-, a', ha', s', b, k1, -, -, -, -, k2, -⟩ := h1 c hc
  obtain rfl := Option.some.inj (hs.symm.trans k1)
  have haa : a' = a := by
    have := ha'.trans hJ.side.symm
    cases a <;> cases a' <;> first | rfl | exact absurd this (by simp [S07.toBool])
  subst haa
  have hK := h3 c hc
  have hK0 : (0:ℝ) < c.disk.filling.1 := lt_trans (by have := S.run.pos; have := S.pos j; positivity) hK
  have h4 : g / 2 * c.disk.filling.1 < runs.length := by
    have e : ((F14.Step.face s runs).increment : ℝ) = runs.length - 2 := by simp [F14.Step.increment]
    rw [e] at k2
    have hr : 0 ≤ (runs.length : ℝ) := Nat.cast_nonneg _
    have h10 : 4 < g * c.disk.filling.1 := by
      have := h9.trans hK
      rwa [div_lt_iff₀ hg0, mul_comm] at this
    have k3 := abs_lt.1 k2
    rcases abs_cases (S07.sideJump (stepOf Φ q red).path a' c'.time) with ⟨h5, -⟩ | ⟨h5, -⟩
    · have h6 : g / 2 < ((runs.length : ℝ) - 2) / c.disk.filling.1 := by linarith [k3.1]
      rw [lt_div_iff₀ hK0] at h6; linarith
    · have h6 : ((runs.length : ℝ) - 2) / c.disk.filling.1 < -(g / 2) := by linarith [k3.2]
      rw [div_lt_iff₀ hK0] at h6; nlinarith
  rintro ⟨i₀, hi₀, hbad⟩
  have h5 := h2 c hc _ s runs hs 0 i₀ (Nat.zero_le _) hi₀
  have hr : (0:ℝ) < runs.length := lt_trans (by positivity) h4
  rw [← sub_div, abs_div, abs_of_pos hr, gt_iff_lt, lt_div_iff₀ hr] at hbad
  simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at h5
  have h6 : ε * (q.1 / 2 * (g / 2)) * S.P j ≤ ε * (g / 2 * c.disk.filling.1) := by nlinarith [mul_pos hε hg0]
  have h7 : ε * (g / 2 * c.disk.filling.1) < ε * runs.length := mul_lt_mul_of_pos_left h4 hε
  linarith
end CriticalFK.P2063
#print axioms CriticalFK.P2063.balanced_of
#print axioms CriticalFK.P2063.slices_of
