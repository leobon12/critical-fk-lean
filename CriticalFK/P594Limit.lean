import CriticalFK.P594Exact
import CriticalFK.P594Mixed
import CriticalFK.P589Surface
import CriticalFK.P70Units

/-! P594: limits of the weighted integrals along one realization. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P594
open I01

/-! The residual triangle count. -/

theorem reservoir_tendsto (hR : S13.U7_4_reservoir) {N p V : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hpar : ∀ j, Even ((V j : ℤ) + (p j : ℤ))) {s t : ℝ} (hs : 0 < s)
    (hp : Tendsto (fun j => (p j : ℝ) / S03.B (N j)) atTop (𝓝 s))
    (hV : Tendsto (fun j => (V j : ℝ) / (2 * N j)) atTop (𝓝 t)) :
    Tendsto (fun j => (N j : ℝ) * S03.volumeMass (p j) (2 * (N j : ℤ) - V j)) atTop
      (𝓝 (S03.d s (1 - t))) := by
  have ht : 0 ≤ t := ge_of_tendsto' hV fun j => by positivity
  have hwin : ∀ᶠ j in atTop, s / 2 ≤ (p j : ℝ) / S03.B (N j) ∧ (p j : ℝ) / S03.B (N j) ≤ 2 * s :=
    (hp.eventually_const_le (by linarith)).and (hp.eventually_le_const (by linarith))
  have hd : Tendsto (fun j => S03.d ((p j : ℝ) / S03.B (N j)) (1 - (V j : ℝ) / (2 * N j))) atTop
      (𝓝 (S03.d s (1 - t))) := by
    have hc := (P188.d_continuousOn (half_pos hs) (2 * s)) (s, t)
      ⟨⟨by simp only; linarith, by simp only; linarith⟩, ht⟩
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp.prodMk_nhds hV, ?_⟩)
    filter_upwards [hwin] with j hj
    exact ⟨hj, by change (0 : ℝ) ≤ _; positivity⟩
  have hz : Tendsto (fun j => (N j : ℝ) * S03.volumeMass (p j) (2 * (N j : ℤ) - V j) -
      S03.d ((p j : ℝ) / S03.B (N j)) (1 - (V j : ℝ) / (2 * N j))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hwin, hN.eventually (hR.1 (s / 2) (2 * s) (by positivity) (by linarith) ε hε)]
      with j h1 h2
    have := h2 (p j) h1.1 h1.2 (V j) (hpar j)
    simpa [Real.dist_eq] using this
  simpa using hz.add hd

theorem reservoir_bound (hR : S13.U7_4_reservoir) {m : ℕ} (hm : 0 < m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ p V : ℕ, cutoff m ((p : ℝ) / S03.B n) ≠ 0 →
      Even ((V : ℤ) + (p : ℤ)) → (n : ℝ) * S03.volumeMass p (2 * (n : ℤ) - V) ≤ K := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (0 : ℝ) < 1 / (2 * m) := by positivity
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (1 : ℝ) / (2 * m) ≤ 2 * m := by rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨4 * Real.exp (-2) / (1 / (2 * (m : ℝ))) ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [hR.1 _ _ h0 h2 1 one_pos] with n hn p V hc hpar
  obtain ⟨c1, c2⟩ := cutoff_ne hm hc
  have a1 := abs_lt.1 (hn p c1 c2 V hpar)
  have a2 := P188.d_le (v := 1 - ((V : ℤ) : ℝ) / (2 * n)) h0 c1
  linarith [a1.2]

/-! Limits of the cutoffs. -/

def perimOf (v : Node) : ℝ := v.elim (fun _ => 0) fun v => v.2.2.2.2.2.2.1 0 0 + v.2.2.2.2.2.2.1 0 1

theorem perimeter_eq (z : PrimaryLimit) (a : S12.Address) : z.perimeter a = perimOf (z.tree a) := by
  unfold PrimaryLimit.perimeter PrimaryLimit.node perimOf
  cases z.tree a <;> rfl

theorem cut_tendsto {Act : Prop} {H : ℕ → Prop} {A : Prop} {p : ℕ → ℝ} {s : ℝ} (m : ℕ)
    (hp0 : ∀ j, 0 ≤ p j) (hp : Tendsto p atTop (𝓝 s)) (h : Act → 0 < s → ∀ᶠ j in atTop, H j ↔ A) :
    Tendsto (fun j => if Act ∧ H j then cutoff m (p j) else 0) atTop
      (𝓝 (if Act ∧ A then cutoff m s else 0)) := by
  have hc := (cutoff_continuous m).continuousAt.tendsto.comp hp
  by_cases ha : Act
  swap
  · simp [ha]
  rcases (ge_of_tendsto' hp hp0).eq_or_lt with hs | hs
  · rw [← hs, cutoff_zero, ite_self]
    rw [← hs, cutoff_zero] at hc
    refine squeeze_zero (fun j => ?_) (fun j => ?_) hc
    · split_ifs; exacts [cutoff_nonneg _ _, le_rfl]
    · split_ifs; exacts [le_rfl, cutoff_nonneg _ _]
  · by_cases hA : A
    · rw [ite_eq_left ⟨ha, hA⟩]
      refine hc.congr' ?_
      filter_upwards [h ha hs] with j hj
      rw [ite_eq_left ⟨ha, hj.2 hA⟩]; rfl
    · rw [ite_eq_right fun h => hA h.2]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h ha hs] with j hj
      rw [ite_eq_right fun h => hA (hj.1 h.2)]

/-! Local parts of the joint limits. -/

variable {c : FiniteChartCode}

def localOf (c : FiniteChartCode) (s : BlockJoint c) : LocalPart c :=
  (localCut c s.2.2,fun b => (s.2.1 b).2)

theorem continuous_localOf (c : FiniteChartCode) : Continuous (localOf c) := by
  unfold localOf localCut
  fun_prop

section Real
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

def limLocal (L : BlockLimits Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) : LocalPart c :=
  (localCut c (L.cut c z),fun b => (L.actual c b z).2)

def place (p : PrimaryData Ω) (j : ℕ) (z : Ω × MosaicMarks) : PalmSample × MosaicMarks :=
  (p.finite j z.1,z.2)

/-- Weighted integrals of the finite maps converge, when the weights converge to a
function of the embedded input. -/
theorem tendsto_raw [IsProbabilityMeasure p.law] (hL : ActualBlockLimits p F L) (hF : F.Borel)
    (hP : ∀ j, 1 < p.scale j) (hfin : ∀ j, Measurable (p.finite j)) (hb : HoleBorel)
    (hread : AEMeasurable (primaryReading p) (p.law.prod mosaicMarkLaw)) (bound : ℕ)
    (h : LocalPart c →ᵇ ℝ) {H : ℕ → PalmSample × MosaicMarks → ℝ} (hHm : ∀ j, Measurable (H j))
    {G : PrimaryReading → ℝ} (hG : Measurable G) {K : ℝ} (hK : 0 ≤ K) (hH : ∀ j w, |H j w| ≤ K)
    (hGK : ∀ v, |G v| ≤ K)
    (hlim : ∀ᵐ z ∂limitChartMeasure p c bound,
      Tendsto (fun j => H j (place p j z)) atTop (𝓝 (G (primaryReading p z)))) :
    Tendsto (fun j => ∫ w in rawChart c bound (p.scale j),
        h (rawLocal c (p.scale j) (F j c) w) * H j w ∂(p.law.map (p.finite j)).prod mosaicMarkLaw)
      atTop (𝓝 (∫ z, h (limLocal L c z) * G (primaryReading p z) ∂limitChartMeasure p c bound)) := by
  have hpl : ∀ j, Measurable (place p j) := fun j => (hfin j).prodMap measurable_id
  have hB := fun j => hb c bound (p.scale j) (F j c) (hP j) (hF j c) []
  have hS : ∀ j, Measurable (finiteJointAt p F c j) := fun j => (hB j).2.2.2.2.comp (hpl j)
  have hE : ∀ j, MeasurableSet (finiteChartEvent p c bound j) := fun j => (hB j).1.preimage (hpl j)
  have hw := (hL.2.2 c bound)
  have hS'' : AEMeasurable (limitJointAt p L c)
      ((p.law.prod mosaicMarkLaw).restrict (stableChartEvent p c bound)) := by
    have ht : AEMeasurable (fun z : Ω × MosaicMarks => (p.limit z.1).tree)
        (p.law.prod mosaicMarkLaw) := measurable_fst.fst.comp_aemeasurable hread
    exact ht.restrict.prodMk ((measurable_pi_iff.2 fun b => hL.1 c b).prodMk (hL.2.1 c)).aemeasurable
  have key := tendsto_mixed (ν := p.law.prod mosaicMarkLaw) (E := finiteChartEvent p c bound)
    (E' := stableChartEvent p c bound) (S := finiteJointAt p F c) (S' := limitJointAt p L c)
    (r := primaryReading p) (fun j => (hE j).nullMeasurableSet) hw.1 (.of_forall fun z hz => hz)
    (fun j => (hS j).aemeasurable) hS'' hread hw.2.2.2.2
    (h.compContinuous ⟨localOf c, continuous_localOf c⟩) (H := fun j z => H j (place p j z)) hG hK
    (fun j z => hH j _) hGK (fun j => ((hHm j).comp (hpl j)).aestronglyMeasurable) hlim
  refine Tendsto.congr (fun j => ?_) key
  have hm : (p.law.map (p.finite j)).prod mosaicMarkLaw =
      (p.law.prod mosaicMarkLaw).map (place p j) := by
    have := Measure.map_prod_map p.law mosaicMarkLaw (hfin j) measurable_id
    rwa [Measure.map_id] at this
  have hi : Measurable fun w => h (rawLocal c (p.scale j) (F j c) w) * H j w :=
    (h.continuous.measurable.comp ((continuous_localOf c).measurable.comp (hB j).2.2.2.2)).mul (hHm j)
  rw [hm, setIntegral_map (hB j).1 hi.aestronglyMeasurable (hpl j).aemeasurable]
  rfl

end Real
end CriticalFK.P594
