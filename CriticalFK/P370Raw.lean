import CriticalFK.S17StatementsGrowthRepaired
import CriticalFK.P372
import CriticalFK.P546Band

/-! P370. Raw traversal costs tend to infinity in probability: a walk with few edges is short.
The compactness contract is used with all denominators equal to one. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P370
open S17

section Walk
variable {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W} {ω : Ω} {j : ℕ}

/-- The ends of a walk are at most (number of edges) times (mesh) apart. -/
theorem dist_ends (hE : OrderedWalkLaws E) {m : ℝ} (hm : EdgeMeshAt E ω j m) {w : W j}
    (hw : E.available ω j w) :
    dist (E.draw ω j w 0) (E.draw ω j w 1) ≤ E.edges ω j w * m := by
  obtain ⟨v0, v1, L, -⟩ := hE.1 ω j w hw
  rw [← v0, ← v1]
  have h : ∀ a ≤ E.edges ω j w, dist (E.vertex ω j w 0) (E.vertex ω j w a) ≤ a * m := by
    intro a
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro ha
      obtain ⟨-, -, e0, e1, -⟩ := L a (a + 1) (Nat.le_succ a) ha
      have h1 := hm w hw a ha 0 1
      rw [e0, e1] at h1
      have h2 := dist_triangle (E.vertex ω j w 0) (E.vertex ω j w a) (E.vertex ω j w (a + 1))
      push_cast
      linarith [ih (by omega)]
  exact h _ le_rfl

/-- With a fine mesh every traversal has many edges. -/
theorem traversalCost_large (hE : OrderedWalkLaws E) {g : S15.ShellGeometry} {s : S15.Shell}
    (hg : g.Valid) (hr : 0 < s.radius) {n : ℕ}
    (hm : EdgeMeshAt E ω j ((g.outer - g.inner) * s.radius / (n + 1))) :
    (n : ℝ≥0∞) < traversalCost E ω j g s := by
  have hd : 0 < (g.outer - g.inner) * s.radius := mul_pos (sub_pos.2 hg.2.2.1) hr
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine lt_of_lt_of_le (b := ((n + 1 : ℕ) : ℝ≥0∞)) (by exact_mod_cast Nat.lt_succ_self n) ?_
  refine le_iInf fun w => le_iInf fun hw => le_iInf fun hT => ?_
  have h1 := dist_ends hE hm hw
  have h2 : g.outer * s.radius - g.inner * s.radius ≤
      dist (E.draw ω j w 0) (E.draw ω j w 1) := by
    have := dist_triangle_left (E.draw ω j w 1).1 s.center (E.draw ω j w 0).1
    have h3 : dist (E.draw ω j w 0) (E.draw ω j w 1) =
      dist (E.draw ω j w 0).1 (E.draw ω j w 1).1 := rfl
    linarith [hT.1, hT.2.1]
  have h4 : (g.outer - g.inner) * s.radius ≤
      (E.edges ω j w : ℝ) * ((g.outer - g.inner) * s.radius / (n + 1)) := by linarith
  rw [← mul_div_assoc, le_div_iff₀ hn, mul_comm] at h4
  have h5 := le_of_mul_le_mul_right h4 hd
  exact_mod_cast h5

/-- The same at all late stages, from the edge mesh near compacts. -/
theorem traversalCost_local (hE : OrderedWalkLaws E) {g : S15.ShellGeometry} {s : S15.Shell}
    (hb : OrdinaryBand O g s) (h : LocalEdgeMesh E ω) (n : ℕ) :
    ∀ᶠ j in atTop, (n : ℝ≥0∞) < traversalCost E ω j g s := by
  filter_upwards [P546.bandData_mesh hE hb h _ (div_pos (mul_pos (sub_pos.2 hb.1.2.2.1) hb.2.1)
    (by positivity : (0 : ℝ) < n + 1))] with j hj
  rw [← P546.bandData_traversal]
  exact traversalCost_large (P546.within_laws hE) hb.1 hb.2.1 hj

end Walk

variable {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}

theorem measurable_costs {E : PassageData Ω O W} (hE : MeasurableReader E)
    (g : S15.ShellGeometry) (s : S15.Shell) (n : ℕ) :
    Measurable (fun ω => (windingCost E ω n g s, traversalCost E ω n g s)) :=
  (P372.measurable_windingCost hE n g s).prodMk (P372.measurable_traversalCost hE n g s)

theorem raw_escape {ν : ℕ → Measure (ℝ≥0∞ × ℝ≥0∞)} {g : S15.ShellGeometry} {s : S15.Shell}
    {ξ α q a b : ℝ} (hC : ScaleCompactness (Ω := Ω) O W ν g s ξ α q a b) (B : ℝ) :
    Tendsto (fun j => ν j {z | z.2 ≤ ENNReal.ofReal B}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_contra hcon
  have hfr : ∃ᶠ j in atTop, η < ν j {z | z.2 ≤ ENNReal.ofReal B} := by
    simpa [Filter.Frequently] using hcon
  obtain ⟨j, hj, hbad⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨r, μ, E, D, hr, -, hX, hlaw⟩ := hC j (fun _ => 1) hj (fun _ => one_pos)
  obtain ⟨hμ, -, hband, hread, hae, -, -⟩ := hX
  obtain ⟨N, hN⟩ := exists_nat_ge B
  have hmeas := measurable_costs (hread 0).2.1 g s
  have hzero : limsup (fun n => μ {ω | traversalCost (E 0) ω n g s ≤ ENNReal.ofReal B}) atTop
      ≤ 1 - μ univ := by
    refine P372.limsup_measure_le (fun n => measurableSet_le (hmeas n).snd measurable_const) ?_
    filter_upwards [hae] with ω hω _
    filter_upwards [traversalCost_local (hread 0).2.2.1 hband (hω.2 0).1 N] with n hn
    refine not_le.2 (lt_of_le_of_lt ?_ hn)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hN
  rw [measure_univ, tsub_self] at hzero
  have hge : η ≤ limsup (fun n => μ {ω | traversalCost (E 0) ω n g s ≤ ENNReal.ofReal B})
      atTop := by
    refine le_limsup_of_frequently_le (Eventually.frequently ?_)
    filter_upwards [hlaw 0] with n hn
    have h1 := (hbad (r n)).le
    have h2 : ((j (r n) : ℤ) - 0).toNat = j (r n) := by simp
    rw [h2] at hn
    rw [← hn, Measure.map_apply (hmeas n) (measurableSet_le measurable_snd measurable_const)] at h1
    exact h1
  exact absurd (hge.trans hzero) (not_le.2 hη)

end CriticalFK.P370
