import CriticalFK.P1645Defs
import CriticalFK.P1644Corner

/-! P1676: the infimum of one side between two cuts is taken at a place of the path: a cut, or a two-sided local minimum. Deterministic. -/
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1676
open F04 P143 P1644 P1645 P1153

variable {f : ℝ≥0 → ℝ}

/-- The values between two cuts, for one real function. -/
def lset (f : ℝ≥0 → ℝ) (c c' : Cut) : Set ℝ :=
  {x | ∃ r : ℝ≥0, c.1 ≤ r ∧ r ≤ c'.1 ∧ (r = c'.1 → c'.2 = true) ∧ x = f r} ∪ {x | c.2 = false ∧ c.1 ≤ c'.1 ∧ x = Function.leftLim f c.1}

theorem lset_val {c c' : Cut} {x : ℝ} (hx : x ∈ lset f c c') : ∃ t, t ∈ Icc c.1 c'.1 ∧ Val f t x := by
  rcases hx with ⟨r, h1, h2, -, h3⟩ | ⟨-, h1, h2⟩
  · exact ⟨r, ⟨h1, h2⟩, .inl h3.symm⟩
  · exact ⟨c.1, ⟨le_rfl, h1⟩, .inr h2.symm⟩

/-- Limits of values in a compact interval are values. -/
theorem lim_val (hf : IsCadlag f) {a b : ℝ≥0} {x : ℝ} {u : ℕ → ℝ≥0} (hu : ∀ n, u n ∈ Icc a b)
    {v : ℕ → ℝ} (hv : ∀ n, Val f (u n) (v n)) (hx : Tendsto v atTop (𝓝 x)) : ∃ t ∈ Icc a b, Val f t x := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨t, ht, h1⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map u) (Eventually.of_forall (f := (U : Filter ℕ)) hu : ∀ᶠ n in U, u n ∈ Icc a b)
  have h1 : Tendsto u U (𝓝 t) := h1
  have h2 : Tendsto v U (𝓝 x) := hx.mono_left hU
  refine ⟨t, ht, ?_⟩
  have h3 : ∀ᶠ n in U, v n = f (u n) ∨ v n = Function.leftLim f (u n) := .of_forall fun n => (hv n).imp Eq.symm Eq.symm
  have h4 : ∀ᶠ n in U, u n = t ∨ (u n < t ∨ t < u n) := .of_forall fun n => by
    rcases lt_trichotomy (u n) t with h | h | h
    exacts [.inr (.inl h), .inl h, .inr (.inr h)]
  have near : ∀ {s : Set ℝ≥0}, (∀ᶠ n in U, u n ∈ s) → Tendsto u U (𝓝[s] t) := fun h => tendsto_nhdsWithin_iff.2 ⟨h1, h⟩
  have fin : ∀ {F : ℝ≥0 → ℝ} {l : ℝ} {s : Set ℝ≥0}, (∀ᶠ n in U, u n ∈ s) → Tendsto F (𝓝[s] t) (𝓝 l) → (∀ᶠ n in U, v n = F (u n)) → x = l :=
    fun h h5 h6 => tendsto_nhds_unique h2 ((h5.comp (near h)).congr' (h6.mono fun n hn => hn.symm))
  rcases Ultrafilter.eventually_or.1 h4 with h | h
  · rcases Ultrafilter.eventually_or.1 h3 with h5 | h5
    · exact .inl (tendsto_nhds_unique (tendsto_const_nhds.congr' (by filter_upwards [h, h5] with n q1 q2; rw [q2, q1])) h2)
    · exact .inr (tendsto_nhds_unique (tendsto_const_nhds.congr' (by filter_upwards [h, h5] with n q1 q2; rw [q2, q1])) h2)
  · rcases Ultrafilter.eventually_or.1 h with h | h
    · refine .inr ?_
      rcases Ultrafilter.eventually_or.1 h3 with h5 | h5
      · exact (fin (s := Iio t) h (hf.tendsto_nhdsLT_leftLim t) h5).symm
      · exact (fin (s := Iio t) h (tendsto_leftLim_left hf t) h5).symm
    · refine .inl ?_
      rcases Ultrafilter.eventually_or.1 h3 with h5 | h5
      · exact (fin (s := Ioi t) h (hf.isRightContinuous t).tendsto h5).symm
      · exact (fin (s := Ioi t) h (tendsto_leftLim_right hf t) h5).symm

/-- **The place of an infimum.** -/
theorem low_place (hf : IsCadlag f) {c c' : Cut} (h0 : sInf (lset f c c') ≠ 0) :
    ∃ t, Val f t (sInf (lset f c c')) ∧ (t = c.1 ∨ t = c'.1 ∨ (BackAt f t (sInf (lset f c c')) ∧ FwdAt f t (sInf (lset f c c')))) := by
  have hne : (lset f c c').Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, Real.sInf_empty] at h0
    exact h0 rfl
  have hb : BddBelow (lset f c c') := by
    refine (((isBounded_image_of_isCadlag_of_isCompact hf (isCompact_Icc (a := c.1) (b := c'.1))).bddBelow).union
      (bddBelow_singleton (a := Function.leftLim f c.1))).mono ?_
    rintro x (⟨r, h1, h2, -, h3⟩ | ⟨-, -, h2⟩)
    · exact .inl ⟨r, ⟨h1, h2⟩, h3.symm⟩
    · exact .inr h2
  obtain ⟨v, -, h1, h2⟩ := exists_seq_tendsto_sInf hne hb
  choose u hu hv using fun n => lset_val (h2 n)
  obtain ⟨t, ht, h3⟩ := lim_val hf hu hv h1
  refine ⟨t, h3, ?_⟩
  rcases eq_or_lt_of_le ht.1 with h4 | h4
  · exact .inl h4.symm
  rcases eq_or_lt_of_le ht.2 with h5 | h5
  · exact .inr (.inl h5)
  have h6 : ∀ r ∈ Ioo c.1 c'.1, sInf (lset f c c') ≤ f r := fun r hr => csInf_le hb (.inl ⟨r, hr.1.le, hr.2.le, fun h => absurd h hr.2.ne, rfl⟩)
  exact .inr (.inr ⟨⟨c.1, h4, fun r hr => h6 r ⟨hr.1, hr.2.trans h5⟩⟩, ⟨c'.1, h5, fun r hr => h6 r ⟨h4.trans hr.1, hr.2⟩⟩⟩)

end CriticalFK.P1676
#print axioms CriticalFK.P1676.low_place
