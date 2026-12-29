import CriticalFK.P2185Land
import CriticalFK.P2186

/-! P2185: the facts `Quiet` on one surface hold for almost every sample, apart from `Generic`. New: the sides are small near the end (`Low`), from the corner path. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2185
open I01 S48 P598 P2067 P1645 P2114 P2069 P143 P1644
open P1153 (path tot)
open P2036 (nd)

/-- The sum of the sides is small at some time before the end (rational times, so that this is measurable). -/
def Low (e : ℝ × P1160.Part) : Prop := ∀ n : ℕ, ∃ q : ℚ, ((q : ℝ).toNNReal : ℝ≥0∞) < e.2.1 ∧ tot e.2.2.2 (q : ℝ).toNNReal < 1 / ((n : ℝ) + 1)

theorem low_null (μ : Measure (ℝ × P1160.Part)) : NullMeasurableSet {e | Low e} μ := by
  have : MeasurableSet {e | Low e} := by
    simp only [Low, ofPred_forall, ofPred_exists]
    refine .iInter fun n => .iUnion fun q => ?_
    exact (measurableSet_lt measurable_const measurable_snd.fst).inter (measurableSet_lt ((P1311.tot_measurable _).comp measurable_snd.snd.snd) measurable_const)
  exact this.nullMeasurableSet

theorem low_limPath {v : S07.CornerPath} (hv : S07.CornerRegular v) {L : ℝ} (hL : 0 < L) {r : ℝ} {A : ℝ≥0∞} : Low (r, ENNReal.ofReal (L * v.1.toReal), A, P661.limPath v L) := by
  intro n
  have hl : (v.1.toNNReal : ℝ≥0∞) = v.1 := ENNReal.coe_toNNReal hv.2.1.ne
  have h0 : 0 < v.1.toNNReal := ENNReal.toNNReal_pos hv.1.ne' hv.2.1.ne
  have h1 : Tendsto (fun t : ℝ≥0 => (v.2.val t).1 + (v.2.val t).2) (𝓝[<] v.1.toNNReal) (𝓝 0) := hv.2.2.1
  have hε : 0 < 1 / ((n : ℝ) + 1) / L := by positivity
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1 (h1.eventually_lt_const hε)
  obtain ⟨q, h2, h3⟩ := exists_rat_btwn (mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.2 (show u < v.1.toNNReal from hu)) hL)
  have hq : (0:ℝ) < q := (mul_nonneg hL.le u.coe_nonneg).trans_lt h2
  have h4 : P1677.fac L * (q : ℝ).toNNReal ∈ Ioo u v.1.toNNReal := by
    have e : ((P1677.fac L * (q : ℝ).toNNReal : ℝ≥0) : ℝ) = L⁻¹ * q := by
      rw [NNReal.coe_mul, P1677.fac, Real.coe_toNNReal _ (inv_pos.2 hL).le, Real.coe_toNNReal _ hq.le]
    constructor <;> rw [← NNReal.coe_lt_coe, e]
    · rw [lt_inv_mul_iff₀ hL]; exact h2
    · rw [inv_mul_lt_iff₀ hL]; exact h3
  refine ⟨q, ?_, ?_⟩
  · change ENNReal.ofReal q < ENNReal.ofReal (L * v.1.toReal)
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq.le).2 h3
  · have h5 : (v.2.val _).1 + (v.2.val _).2 < 1 / ((n : ℝ) + 1) / L := hsub h4
    rw [P1677.tot_limPath]
    rw [lt_div_iff₀ hL] at h5
    linarith

theorem fan_low : FanAe Low := by
  intro Ω Z _ _ T Φ h
  refine .of_forall fun q hT hr s a n d => ?_
  exact low_limPath ((hT.pair s).1.regular a) (mul_pos hr (P660.size_pos (hT.pair s).2.1 a []))

/-- **All facts but the genericity.** -/
theorem quiet_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) (he : K13.HasExploration (inputLaw x)) :
    ∀ᵐ ω ∂x.primary.law, Generic (surfaceInput x ω) → Quiet (surfaceInput x ω) := by
  obtain ⟨hp, hm⟩ := P590.extraction_of hx
  have hQ : FanAe NodeTyp := fun _ _ _ _ _ _ h => fan_typ h
  have h2 : ∀ᵐ ω ∂x.primary.law, ∀ A, NodeTyp (P1160.val (x.primary.limit ω) A) := by
    rcases hp with h | ⟨n, h⟩
    exacts [raw_has hQ (fun μ _ => nodeTyp_null μ) hT hF ⟨h, hm⟩, exact_has hQ (fun μ _ => nodeTyp_null μ) hT hF h]
  have h3 : ∀ᵐ ω ∂x.primary.law, ∀ A, Low (P1160.val (x.primary.limit ω) A) := by
    rcases hp with h | ⟨n, h⟩
    exacts [raw_has fan_low (fun μ _ => low_null μ) hT hF ⟨h, hm⟩, exact_has fan_low (fun μ _ => low_null μ) hT hF h]
  filter_upwards [P1860.fit_ae hT hF hx, h2, h3, P2186.Gap3_of hT hF κ Ω x hx he] with ω a1 a2 a3 a4 G
  have hne : ∀ s, ix s ≠ 1 - ix s := fun s => by cases s <;> decide
  have pos : ∀ b s (t : ℝ≥0), (t : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) b) → 0 < sideVal (path (nd (surfaceInput x ω) b)) s t := fun b s t ht =>
    not_le.1 fun h => (a2 b).1 0 t 0 ht ⟨ix s, 1 - ix s, hne s, .inr (.inl (.inl h))⟩
  refine ⟨⟨P2066.facts_of a1.1, pos, G⟩, a4, fun b s t ht => not_le.1 fun h => (a2 b).1 0 t 0 ht ⟨ix s, 1 - ix s, hne s, .inr (.inl (.inr h))⟩, fun b s t ht hd h => ?_, fun b ε hε => ?_⟩
  · rcases hd with rfl | hd
    · exact (a2 b).1 0 0 0 ht ⟨ix s, 1 - ix s, hne s, .inr (.inr (.inr (.inr (.inl h))))⟩
    · exact (a2 b).1 0 t 0 ht ⟨ix s, 1 - ix s, hne s, .inr (.inr (.inl ⟨hd, .inl h⟩))⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, q1, q2⟩ := a3 b n
    refine ⟨_, q1, ?_⟩
    have h4 := pos b .right _ q1
    have e : tot (path (nd (surfaceInput x ω) b)) (q : ℝ).toNNReal = sideVal (path (nd (surfaceInput x ω) b)) .left (q : ℝ).toNNReal + sideVal (path (nd (surfaceInput x ω) b)) .right (q : ℝ).toNNReal := rfl
    have q2 : tot (path (nd (surfaceInput x ω) b)) (q : ℝ).toNNReal < _ := q2
    linarith

/-- **No accidents**, almost surely. -/
def GenericAe : Prop := OnSamples fun x ω => Generic (surfaceInput x ω)

/-- **Ring points lie in the cells of the callers on whose rims they are**, almost surely. -/
def MeetsAe : Prop := OnSamples fun x ω => ∀ D V, Toured (surfaceInput x ω) D V → Meets (surfaceInput x ω) D V

theorem gap2_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : GenericAe) (h2 : MeetsAe) : CriticalFK.P2114.Gap2 := by
  intro κ Ω _ x hx he
  filter_upwards [quiet_ae hT hF hx he, h1 κ Ω x hx he, h2 κ Ω x hx he] with ω a1 a2 a3 D V T
  exact land_of (a1 a2) T (a3 D V T)

end CriticalFK.P2185
#print axioms CriticalFK.P2185.gap2_of
