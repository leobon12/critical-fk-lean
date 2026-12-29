import CriticalFK.P2123Size
import CriticalFK.P2123Tie
import CriticalFK.P2123Good

/-! P2123: limits given one key. What holds surely at a limit scale; the limit of the perimeter of a child; the arc of the
child of a bridge as a continuous function of the arc before the jump. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2123
open I01 P564 P1192

section Sure
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

/-- Realized, large, typical, with scales close to s. -/
theorem surely_near (h : IsBlockExtraction p F L) (hc : c.Separable) {U : Set ChartScales} (hU : U ∈ 𝓝 s) (M : ℝ) :
    Surely p c bound s fun j z => c.Realized (p.finite j z.1) (p.scale j) z.2 ∧
      KeyTypical c (p.scale j) (rawChartKey c (p.finite j z.1) (p.scale j) z.2) ∧
      finiteScales c (p.finite j z.1) (p.scale j) z.2 ∈ U ∧ M < p.scale j := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  intro κ hκ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hκ.1, hκ.2 hU, h.1.1.1.eventually_gt_atTop M] with j j1 j2 j3
  have hk : MeasurableSet {z | finiteKey p c j z = κ j} :=
    finiteKey_measurable (h.1.1.2.1 j).2.1 (measurableSet_singleton _)
  have h1 : ∀ᵐ z ∂finiteChartMeasure p c bound j, z ∈ finiteChartEvent p c bound j :=
    ae_restrict_mem₀ (borel.marks Ω p h.1 c bound j).1
  have hac : givenKey p c bound j (κ j) ≪ finiteChartMeasure p c bound j := ProbabilityTheory.cond_absolutelyContinuous
  refine (ae_iff.1 ?_).symm
  filter_upwards [hac.ae_le h1, ProbabilityTheory.ae_cond_mem hk] with z z1 z3
  have z3 : finiteKey p c j z = κ j := z3
  refine ⟨z1.2, ?_, ?_, j3⟩
  · change KeyTypical c (p.scale j) (finiteKey p c j z)
    rw [z3]; exact j1.2.1
  · rw [← key_scales hc z1, z3]; exact j2

/-- At s there are samples with fine callers under every sure event. -/
def Picks (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales) : Prop :=
  ∀ b k, ∃ ρ : ℕ, ∀ A : ℕ → Ω × MosaicMarks → Prop, Surely p c bound s A →
    ∃ j z, z ∈ finiteChartEvent p c bound j ∧ z ∈ Fine p b k ρ j ∧ A j z

theorem Picks.some (hp : Picks p c bound s) {A : ℕ → Ω × MosaicMarks → Prop} (hA : Surely p c bound s A) :
    ∃ j z, z ∈ finiteChartEvent p c bound j ∧ A j z := by
  obtain ⟨ρ, h⟩ := hp [] 0
  obtain ⟨j, z, h1, -, h2⟩ := h A hA
  exact ⟨j, z, h1, h2⟩

theorem picks_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : IsBlockExtraction p F L) (hc : c.Separable) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), (∃ κ, AlongKeys p c bound s κ) → Picks p c bound s := by
  have hm : ∀ j, Measurable (p.finite j) := fun j => (h.1.1.2.1 j).2.1
  have hf := fine_ae h1 h3 h.1 c bound
  have key : ∀ b : S12.Address, ∀ k : ℕ, ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), (∃ κ, AlongKeys p c bound s κ) →
      ∃ r, ∀ A : ℕ → Ω × MosaicMarks → Prop, Surely p c bound s A →
        ∃ᶠ j in atTop, ∃ z ∈ finiteChartEvent p c bound j, z ∈ Fine p b k r j ∧ A j z := fun b k =>
    tie h hc (fun r j => fine_measurable hm b k r j) (fun r r' j => fine_mono b k r r' j) (hf.mono fun z hz => hz b k)
  filter_upwards [ae_all_iff.2 fun b => ae_all_iff.2 (key b)] with s hs hκ b k
  obtain ⟨r, hr⟩ := hs b k hκ
  refine ⟨r, fun A hA => ?_⟩
  obtain ⟨j, z, a1, a2, a3⟩ := (hr A hA).exists
  exact ⟨j, z, a1, a2, a3⟩

/-- A number which is read continuously from the scales, up to P^(3/4), converges. -/
theorem read_limit (h : IsBlockExtraction p F L) (hc : c.Separable) {J : ChartScales → ℝ} (hJ : Continuous J) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Surely p c bound s fun j z => |J (finiteScales c (p.finite j z.1) (p.scale j) z.2) - J s| < ε ∧
      K * (p.scale j ^ (3/4 : ℝ) / p.scale j) < ε := by
  have h1 : Tendsto (fun P : ℝ => K * (P ^ (3/4 : ℝ) / P)) atTop (𝓝 (K * 0)) := by
    refine Tendsto.const_mul _ (((tendsto_rpow_neg_atTop (y := (1/4 : ℝ)) (by norm_num))).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with P hP
    rw [eq_div_iff hP.ne', ← Real.rpow_add_one hP.ne']; norm_num
  rw [mul_zero] at h1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h1.eventually_lt_const hε)
  exact (surely_near h hc (hJ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)) M).mono fun j z hz => ⟨hz.2.2.1, hM _ hz.2.2.2.le⟩

/-- **The perimeter of the child of a designated jump converges, and its limit is positive.** -/
theorem size_limit (h : IsBlockExtraction p F L) (hc : c.Separable) (hP : Picks p c bound s) {x₀ P₀ m₀} (N : P1684.Nice c x₀ P₀ m₀) (hD : Distinct m₀)
    (hm₀ : MarksSeparate (P865.reqs c) m₀) {t b} (hb : BornAt p c bound s t b) : ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε →
      Surely p c bound s fun j z => ∀ d, childCaller c t (p.finite j z.1) (p.scale j) z.2 = some d → |(d.disk.filling.1 : ℝ) / p.scale j - r| < ε := by
  obtain ⟨⟨r, hr, hj⟩, -, hborn⟩ := hb
  obtain ⟨J, K, hJ, hread⟩ := size_read hc N hD hm₀ hr hj
  have near : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => 0 < p.scale j ∧ c.Realized (p.finite j z.1) (p.scale j) z.2 ∧
      ∀ d, childCaller c t (p.finite j z.1) (p.scale j) z.2 = some d → |(d.disk.filling.1 : ℝ) / p.scale j - J s| < ε ∧
        (cutoffOf r : ℝ) ≤ d.disk.filling.1 / p.scale j + ε := fun ε hε => by
    refine ((surely_near h hc univ_mem 0).and (read_limit h hc hJ K (half_pos hε))).mono fun j z hz => ?_
    obtain ⟨⟨z1, z2, -, z4⟩, z5, z6⟩ := hz
    refine ⟨z4, z1, fun d hd => ?_⟩
    obtain ⟨y1, y2⟩ := hread _ _ _ z4 z1 z2 d hd
    refine ⟨?_, by linarith⟩
    have := abs_sub_le ((d.disk.filling.1 : ℝ) / p.scale j) (J (finiteScales c (p.finite j z.1) (p.scale j) z.2)) (J s)
    linarith
  refine ⟨J s, ?_, fun ε hε => (near ε hε).mono fun j z hz d hd => (hz.2.2 d hd).1⟩
  have hcut : (0 : ℝ) < cutoffOf r := by
    obtain ⟨j, z, z1, -⟩ := hP.some (surely_near h hc (univ_mem (f := 𝓝 s)) 0)
    exact_mod_cast (jump_index hj ((P865.adm_of z1.2.1).valid t r hr)).1
  obtain ⟨j, z, -, ⟨z1, z2, z3⟩, d, hd, -⟩ := hP.some ((near (cutoffOf r / 4) (by positivity)).and hborn)
  obtain ⟨y1, y2⟩ := z3 d hd
  linarith [(abs_lt.1 y1).2]

/-- **The labels of a pool converge**: the mark over the perimeter of the old rim. -/
theorem label_limit (h : IsBlockExtraction p F L) (hc : c.Separable) {a : S12.Address} {w : ℝ} (hw : 0 < w)
    (hR : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => ∃ d, mosaicCaller (p.finite j z.1) a = some d ∧ |(d.originalRim.length : ℝ) / p.scale j - w| < ε)
    {k : ℕ} (hk : (a, k + 1) ∈ c.key.marks) {ε : ℝ} (hε : 0 < ε) :
    Surely p c bound s fun j z => |poolLabel (p.finite j z.1) a k - markOf c a (k + 1) s / w| < ε := by
  have hdiv : ContinuousAt (fun t : ℝ × ℝ => t.1 / t.2) (markOf c a (k+1) s, w) := continuousAt_fst.div continuousAt_snd hw.ne'
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 hdiv ε hε
  refine (((surely_near h hc univ_mem 0).and (read_limit h hc (markOf_continuous c a (k + 1)) 0 hη)).and (hR η hη)).mono fun j z hz => ?_
  obtain ⟨⟨⟨-, -, -, z1⟩, z2, -⟩, d, z3, z4⟩ := hz
  have e1 : poolLabel (p.finite j z.1) a k =
      markOf c a (k+1) (finiteScales c (p.finite j z.1) (p.scale j) z.2) / ((d.originalRim.length : ℝ) / p.scale j) := by
    rw [mark_read hk, div_div_div_cancel_right₀ z1.ne']
    simp only [poolLabel, labelIn, z3, Option.map_some, Option.getD_some, rimPlace, birthMarkValue]
    cases d.targetAt (p.finite j z.1).2.1 k <;> simp
  rw [e1]
  refine hball (x := (_, _)) ?_
  rw [Prod.dist_eq]
  exact max_lt (by rw [Real.dist_eq]; exact z2) (by rw [Real.dist_eq]; exact z4)

end Sure

/-! ### The arc of the child of a bridge -/

/-- Ends of the old rim, start and slope before the jump; perimeter before the jump and of the child; place of the child. -/
def kLo (l a w S o : ℝ) : ℝ := l + (max (a * S) o - a * S) / (w * S)
def kHi (l h a w S J o : ℝ) : ℝ := l + (min (a * S + (h - l) * (w * S)) (o + J) - a * S) / (w * S)
def kStart (a S J o : ℝ) : ℝ := (max (a * S) o - o) / J
def kSlope (w S J : ℝ) : ℝ := w * S / J

/-- Everything about the child depends continuously on the data before the jump. -/
theorem kid_close {l h a w S J o ε : ℝ} (hw : 0 < w * S) (hJ : 0 < J) (hε : 0 < ε) : ∃ δ > 0, ∀ l' h' a' w' S' J' o' : ℝ,
    |l' - l| < δ → |h' - h| < δ → |a' - a| < δ → |w' - w| < δ → |S' - S| < δ → |J' - J| < δ → |o' - o| < δ →
    |kLo l' a' w' S' o' - kLo l a w S o| < ε ∧ |kHi l' h' a' w' S' J' o' - kHi l h a w S J o| < ε ∧
    |kStart a' S' J' o' - kStart a S J o| < ε ∧ |kSlope w' S' J' - kSlope w S J| < ε ∧ |w' * S' - w * S| < ε ∧
    (a * S < o → a' * S' < o') ∧ (o + J < a * S + (h - l) * (w * S) → o' + J' < a' * S' + (h' - l') * (w' * S')) := by
  let X : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := (l, h, a, w, S, J, o)
  have c1 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => kLo v.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2) X := by
    unfold kLo
    exact ContinuousAt.add (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) hw.ne')
  have c2 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => kHi v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2) X := by
    unfold kHi
    exact ContinuousAt.add (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) hw.ne')
  have c3 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => kStart v.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2) X := by
    unfold kStart
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hJ.ne'
  have c4 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => kSlope v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1) X := by
    unfold kSlope
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hJ.ne'
  have c5 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.2.1 * v.2.2.2.2.1) X := by fun_prop
  have e1 : ∀ᶠ v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ in 𝓝 X, a * S < o → v.2.2.1 * v.2.2.2.2.1 < v.2.2.2.2.2.2 := by
    by_cases q : a * S < o
    · have k1 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.1 * v.2.2.2.2.1) X := by fun_prop
      have k2 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.2.2.2.2) X := by fun_prop
      exact (k1.eventually_lt k2 q).mono fun _ hv _ => hv
    · exact .of_forall fun _ hq => absurd hq q
  have e2 : ∀ᶠ v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ in 𝓝 X, o + J < a * S + (h - l) * (w * S) →
      v.2.2.2.2.2.2 + v.2.2.2.2.2.1 < v.2.2.1 * v.2.2.2.2.1 + (v.2.1 - v.1) * (v.2.2.2.1 * v.2.2.2.2.1) := by
    by_cases q : o + J < a * S + (h - l) * (w * S)
    · have k1 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.1 * v.2.2.2.2.1 + (v.2.1 - v.1) * (v.2.2.2.1 * v.2.2.2.2.1)) X := by fun_prop
      have k2 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.2.2.2.2 + v.2.2.2.2.2.1) X := by fun_prop
      exact (k2.eventually_lt k1 q).mono fun _ hv _ => hv
    · exact .of_forall fun _ hq => absurd hq q
  have b := fun {f : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} (hf : ContinuousAt f X) => hf.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1 ((b c1).and ((b c2).and ((b c3).and ((b c4).and ((b c5).and (e1.and e2))))))
  refine ⟨δ, hδ, fun l' h' a' w' S' J' o' g1 g2 g3 g4 g5 g6 g7 => ?_⟩
  exact hall (y := (l', h', a', w', S', J', o')) (by
    simp only [X, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨g1, g2, g3, g4, g5, g6, g7⟩)

end CriticalFK.P2123
#print axioms CriticalFK.P2123.size_limit
#print axioms CriticalFK.P2123.label_limit
#print axioms CriticalFK.P2123.kid_close
#print axioms CriticalFK.P2123.picks_ae
