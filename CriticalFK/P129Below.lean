import CriticalFK.P129WDist
import CriticalFK.P129Slab
import CriticalFK.P124Proxy
import CriticalFK.P126Versions
import CriticalFK.P130Geom

/-! P129. Comparison of the lengths of the weighted proxies of two fields which differ by a continuous
function, for all paths at once; the weight of the strip. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06

theorem weightedLength_len {D D' : ℂ → ℂ → ℝ≥0∞} {w : ℂ → ℝ≥0∞} {p : ℝ → ℂ} {M : ℝ≥0∞}
    (h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → length D p a b ≤ M * length D' p a b) :
    weightedLength D w p ≤ M * weightedLength D' w p := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  have hS : ∑ i ∈ Finset.range n, (⨅ u ∈ Icc (t i) (t (i + 1)), w (p u)) *
      length D' p (t i) (t (i + 1)) ≤ weightedLength D' w p := by
    unfold weightedLength
    exact le_iSup_of_le n (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le h0 (le_iSup_of_le hn le_rfl))))
  refine le_trans ?_ (mul_le_mul_right hS M)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  refine (mul_le_mul_right (h _ _ (h0 ▸ ht (Nat.zero_le i)) (ht (Nat.le_succ i)) (hn ▸ ht hi)) _).trans (le_of_eq ?_)
  ring

/-- **All lengths compare**, with one null set for all sets `W` and factors `M`. -/
theorem below_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    (hU : IsConnected (points U)) {h g : Ω → Fld U} {f : Ω → ℂ → ℝ} (hh : Measurable h) (hg : Measurable g)
    (Hh : MoT.Anc.LocGFF U (P.map h)) (Hg : MoT.Anc.LocGFF U (P.map g))
    (hf : ∀ᵐ ω ∂P, ContinuousOn (f ω) (points U) ∧ g ω = h ω + regular U (f ω))
    {w : ℂ → ℝ≥0∞} (hw : ContinuousOn w (points U)) :
    ∀ᵐ ω ∂P, ∀ (W : Set ℂ) (M : ℝ≥0∞), W ⊆ points U →
      (∀ z ∈ W, ENNReal.ofReal (Real.exp (xi0 * f ω z)) ≤ M) →
      Below W M (weightedDistance (points U) (localProxy U (g ω)) w)
        (weightedDistance (points U) (localProxy U (h ω)) w) := by
  have hv := P126.U4_6_versions_repaired_of P124.D4_6_proxy_repaired_of P U h g f hh hg Hh Hg hf
  have i1 := ae_of_ae_map hh.aemeasurable (P124.localProxy_version.2.1 U _ Hh hU)
  have i2 := ae_of_ae_map hg.aemeasurable (P124.localProxy_version.2.1 U _ Hg hU)
  filter_upwards [hv, i1, i2] with ω hv i1 i2 W M hW hM p
  let q : InteriorPath (points U) := ⟨p.1, fun t ht => hW (p.2 t ht)⟩
  have e1 := length_weighted i2 U.isOpen hw q
  have e2 := length_weighted i1 U.isOpen hw q
  change length _ q.1 0 1 ≤ M * length _ q.1 0 1
  rw [e1, e2]
  refine weightedLength_len fun a b ha hab hb => ?_
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    constructor <;> nlinarith [ht.1, ht.2]
  let r : InteriorPath (points U) := ⟨⟨piece q.1 a b, by unfold piece; exact q.1.continuous.comp (by fun_prop)⟩,
    fun t ht => q.2 _ (hmem t ht)⟩
  have h1 : length (localProxy U (g ω)) r.1 0 1 = length (localProxy U (g ω)) q.1 a b := length_piece _ _ hab
  have h2 : length (localProxy U (h ω)) r.1 0 1 = length (localProxy U (h ω)) q.1 a b := length_piece _ _ hab
  rw [← h1, ← h2, hv r]
  exact weightedLength_le_length fun t ht => hM _ (p.2 _ (hmem t ht))

/-- Change of coordinates by a continuous map. -/
theorem Below.comp {W V : Set ℂ} {M : ℝ≥0∞} {D D' : ℂ → ℂ → ℝ≥0∞} (h : Below W M D D') {Φ : ℂ → ℂ}
    (hΦ : Continuous Φ) (hV : ∀ z ∈ V, Φ z ∈ W) :
    Below V M (fun x y => D (Φ x) (Φ y)) (fun x y => D' (Φ x) (Φ y)) := fun p =>
  h ⟨⟨fun t => Φ (p.1 t), hΦ.comp p.1.continuous⟩, fun t ht => hV _ (p.2 t ht)⟩

theorem strip_connected : IsConnected (points quantumStrip) := by
  have e : points quantumStrip = {z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < Real.pi} := by
    ext z; exact P130.mem_strip
  have hc : Convex ℝ (points quantumStrip) := by
    rw [e]
    exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt Real.pi)
  exact ⟨⟨Complex.I, P130.mem_strip.2 (by simp; linarith [Real.pi_gt_three])⟩, hc.isPreconnected⟩

theorem half_connected : IsConnected (points hWin) := by
  have hc : Convex ℝ (points hWin) := convex_halfSpace_im_gt 0
  exact ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, hc.isPreconnected⟩

theorem upperWeight_cont (γ : ℝ) : ContinuousOn (upperWeight γ) (points quantumStrip) := by
  unfold upperWeight
  have h1 : Continuous stripRadius := by unfold stripRadius; fun_prop
  refine ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
    (h1.continuousOn.rpow_const fun z hz => Or.inl ?_))
  have := P130.mem_strip.1 hz
  exact (lt_min one_pos (lt_min this.1 (by linarith [this.2]))).ne'

end CriticalFK.P129
