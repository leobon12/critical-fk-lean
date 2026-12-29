import CriticalFK.P58Square
import CriticalFK.P58BoundaryGoodSpatial
import CriticalFK.P58BoundaryDiagonal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S32

def scaledDensity {U : Window} (c : ℝ) (f : C(ℝ, ℝ)) (b n : ℝ) (k : Option ℝ) (T : ℝ)
    (h : Fld U) (x : ℝ) : ℝ := c * (f x * density b n k T h x)

lemma scaled_pair_integral {U : Window} (P : Measure (Fld U)) (c d : ℝ) (f : C(ℝ, ℝ))
    (b n : ℝ) (k k' : Option ℝ) (T T' : ℝ) (x y : ℝ) :
    (∫ h, scaledDensity c f b n k T h x * scaledDensity d f b n k' T' h y ∂P) =
      ((c * f x) * (d * f y)) * (∫ h, density b n k T h x * density b n k' T' h y ∂P) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun h => by unfold scaledDensity; ring

lemma density_nonneg {U : Window} {b n T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (hnT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) (h : Fld U) (x : ℝ) : 0 ≤ density b n k T h x := by
  cases k with
  | none =>
    change 0 ≤ if goodEvent b n T h x then _ else _
    split_ifs
    · exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    · exact le_rfl
  | some δ =>
    change 0 ≤ if goodEvent b n T h x then _ else _
    split_ifs with hg
    · apply mul_nonneg (Real.exp_pos _).le
      exact (P57.weight_bounds (hk δ rfl).1
        ((Real.rpow_nonneg hT _).trans (hg T ⟨hnT, le_rfl⟩))).1
    · exact le_rfl

lemma scaled_pair_bound {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ}
    (ha : Admissible z r K a) {b n T T' : ℝ} (hb : 0 ≤ b) (hn : a ≤ n)
    (hT : n ≤ T) (hT' : n ≤ T') {k k' : Option ℝ} (hk : KindOK k) (hk' : KindOK k')
    {c d : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M)
    {x y : ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hm : (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) ≤ H) :
    (∫ h, scaledDensity c f b n k T h x * scaledDensity d f b n k' T' h y
      ∂S01.diskLaw z r) ∈ Icc 0 (M ^ 2 * H) := by
  rw [scaled_pair_integral]
  have hp : 0 ≤ (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) :=
    integral_nonneg fun h => mul_nonneg
      (density_nonneg hb (by linarith [ha.2.2.2.1]) hT hk h x)
      (density_nonneg hb (by linarith [ha.2.2.2.1]) hT' hk' h y)
  have hc0 : 0 ≤ (c * f x) * (d * f y) := by positivity [hf.2 x, hf.2 y, hc.1, hd.1]
  have hcM : (c * f x) * (d * f y) ≤ M ^ 2 := by
    have hx : c * f x ≤ M := by
      calc
        _ ≤ 1 * M := mul_le_mul hc.2 ((le_abs_self _).trans (hfM x)) (hf.2 x) (by norm_num)
        _ = _ := one_mul _
    have hy : d * f y ≤ M := by
      calc
        _ ≤ 1 * M := mul_le_mul hd.2 ((le_abs_self _).trans (hfM y)) (hf.2 y) (by norm_num)
        _ = _ := one_mul _
    simpa only [pow_two] using mul_le_mul hx hy (mul_nonneg hd.1 (hf.2 y)) hM
  exact ⟨mul_nonneg hc0 hp, mul_le_mul hcM hm hp (sq_nonneg M)⟩

lemma scaled_version {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ}
    (ha : Admissible z r K a) {b n T : ℝ} (hb : 0 ≤ b) (hn : a ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) (c : ℝ) :
    BoundedKernel (S01.diskLaw z r) (scaledDensity c f b n k T) :=
  (good_weighted_version ha hb hn hT hk hf hM hfM).const_mul c

lemma scaled_mass {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    (c b n : ℝ) (k : Option ℝ) (T : ℝ) (h : Fld U) :
    (∫ x in K, scaledDensity c f b n k T h x) = c * S32.mass f (density b n k T) h := by
  rw [mass_restrict hf]
  exact integral_const_mul _ _

lemma tendsto_scaled_pair {ι : Type*} {l : Filter ι} {U : Window} (P : Measure (Fld U))
    (c d : ℝ) (f : C(ℝ, ℝ)) (b n : ℝ) (k k' : ι → Option ℝ) (T T' : ι → ℝ)
    (x y : ℝ) {L : ℝ}
    (hL : Tendsto (fun p => ∫ h, density b n (k p) (T p) h x * density b n (k' p) (T' p) h y ∂P)
      l (𝓝 L)) :
    Tendsto (fun p => ∫ h, scaledDensity c f b n (k p) (T p) h x *
      scaledDensity d f b n (k' p) (T' p) h y ∂P) l (𝓝 (((c * f x) * (d * f y)) * L)) := by
  simpa only [scaled_pair_integral] using hL.const_mul ((c * f x) * (d * f y))

lemma tendsto_pairDiff {ι Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {l : Filter ι} {P : Measure Ω} [IsFiniteMeasure P] {A B : ι → Ω → X → ℝ}
    (hv : ∀ᶠ p in l, BoundedKernel P (A p) ∧ BoundedKernel P (B p)) (q : X × X)
    {aa ab ba bb : ℝ}
    (haa : Tendsto (fun p => ∫ h, A p h q.1 * A p h q.2 ∂P) l (𝓝 aa))
    (hab : Tendsto (fun p => ∫ h, A p h q.1 * B p h q.2 ∂P) l (𝓝 ab))
    (hba : Tendsto (fun p => ∫ h, B p h q.1 * A p h q.2 ∂P) l (𝓝 ba))
    (hbb : Tendsto (fun p => ∫ h, B p h q.1 * B p h q.2 ∂P) l (𝓝 bb))
    (hz : aa - ab - ba + bb = 0) :
    Tendsto (fun p => pairDiff P (A p) (B p) q) l (𝓝 0) := by
  rw [← hz]
  apply (((haa.sub hab).sub hba).add hbb).congr'
  exact hv.mono fun p hp => (pairDiff_expand hp.1 hp.2 q).symm

lemma critical_eventually (N : ℝ) : ∀ᶠ p : ℝ × ℝ in criticalFilter, p.1 ∈ Icc (0 : ℝ) gapMax ∧ N ≤ p.2 :=
  eventually_mem_nhdsWithin.prod_mk (eventually_ge_atTop N)

lemma critical_zero_tendsto : Tendsto (fun T : ℝ => ((0 : ℝ),T)) atTop criticalFilter := by
  apply Tendsto.prodMk
  · exact tendsto_const_nhdsWithin (show (0 : ℝ) ∈ Icc 0 gapMax from ⟨le_rfl, gapMax_mem.1.le⟩)
  · exact tendsto_id

lemma pairVolume_ae {K : Set ℝ} (hK : MeasurableSet K) :
    ∀ᵐ q ∂pairVolume K, q.1 ∈ K ∧ q.2 ∈ K ∧ q.1 ≠ q.2 := by
  have hd : ∀ᵐ q ∂pairVolume K, q.1 ≠ q.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact ae_of_all _ fun x => ((volume.restrict K).ae_ne x).mono fun y hy => Ne.symm hy
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK), hd] with q hx hy hxy
  exact ⟨hx, hy, hxy⟩

end CriticalFK.P58.Boundary
