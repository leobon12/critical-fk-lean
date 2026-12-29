import CriticalFK.P1888Spread
import CriticalFK.P1888Links
import CriticalFK.P1888Near

/-! P1888: at one good sample the links of the central loop are spread by the length of the limit loop (`mean_at`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1888
open I01 K13 P1869 P1867
open P560 (labelAt)

/-- One finite map: the mean over the links is near to the mean over the letters. -/
theorem link_error {z : PalmSample} {pair} (h : embeddedCut (markedLoop z) = some pair) (hN : 0 < (centralPanel z).length)
    {f : ST1.Sphere → ℝ} {G : Fin (centralPanel z).length → ℝ} {ε : ℝ}
    (hb : ∀ (t : ST1.Flag (ST4.size z.1)) i, t ∈ (centralPanel z).sliceFlags ((centralPanel z).baseIndex i) ((centralPanel z).baseIndex i + 1) →
      |f (P1830.startAt (P704.bareOf z) t) - G i| ≤ ε) :
    |P1830.linkMean (P704.bareOf z) (P1830.loopThrough (P704.bareOf z) z.2.2) f - ((centralPanel z).length : ℝ)⁻¹ * ∑ i, G i| ≤ ε := by
  obtain ⟨ι, b1, b2, b3⟩ := central_links h
  have hNp : (0 : ℝ) < (centralPanel z).length := by exact_mod_cast hN
  have e1 : P1830.linkMean (P704.bareOf z) (P1830.loopThrough (P704.bareOf z) z.2.2) f = ((centralPanel z).length : ℝ)⁻¹ *
      ∑ t ∈ P85.starts (ST1.representative z.2.1.1.1) (markedLoop z).loop, f (P1830.startAt (P704.bareOf z) t) := by
    rw [← b3]
    unfold P1830.linkMean
    rw [links_eq z]
    rfl
  rw [e1, ← links_sum b2 b3 G, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hNp), inv_mul_le_iff₀ hNp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ε fun t ht => hb t _ (b1 t ht)).trans ?_)
  rw [b3, nsmul_eq_mul]

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- **One sample.** -/
theorem mean_at (S : Seen x.primary ω) {φ : ℝ → Sph} (hφ : Continuous φ) {T : ℕ → Sph}
    (hT : ∀ n, φ (labelAt (x.primary.limit ω).tree [] n) = T n)
    (hG : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ spotAt x j ω n, dist y (T n) < ε) {r : ℕ → ℕ} (hr : StrictMono r)
    (hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z, dist (surfaceMap .marks x ω (r j) z) z ≤ ε) {f : ST1.Sphere → ℝ} (hf : Continuous f) :
    Tendsto (fun j => P1830.linkMean (P704.bare x (r j) ω) (centralAt x (r j) ω) f) atTop (𝓝 (∫ t in (0 : ℝ)..1, f (φ t))) := by
  have ht := hr.tendsto_atTop
  have H := S.central_run
  obtain ⟨hN, hs⟩ := slots_spread (N := fun j => (centralPanel (x.primary.finite (r j) ω)).length)
    (O := fun j => (centralPanel (x.primary.finite (r j) ω)).outer) (B := fun j i => (centralPanel (x.primary.finite (r j) ω)).baseIndex i)
    (P := fun j => x.primary.scale (r j)) (H.scale.comp ht) H.pos (H.outer.comp ht) (ht.eventually H.base)
    fun ε hε => ht.eventually (slots_count S hε)
  have hroot : ∀ᶠ j in atTop, ∃ pair, embeddedCut (markedLoop (x.primary.finite j ω)) = some pair := by
    filter_upwards [S.typ.conv.caller []] with j ⟨c, hc, _⟩
    unfold finiteCaller at hc
    obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨pair, h1⟩
  refine (hs (fun t => f (φ t)) (hf.comp hφ)).congr_dist (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, u⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  filter_upwards [hN, ht.eventually hroot, ht.eventually (ring_near S hφ hT hG (half_pos hδ)), hn (δ / 4) (by positivity),
    ht.eventually H.base] with j a1 ⟨pair, a2⟩ a3 a4 a5
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
  refine (link_error a2 a1 fun t i hi => ?_).trans_lt (half_lt_self hε)
  have c2 := a3 _ (a5 i) _ (mem_iUnion₂.2 ⟨t, hi, mem_range_self (ST1.triangleCorner 0)⟩)
  have c3 := a4 (P1830.startAt (P704.bareOf (x.primary.finite (r j) ω)) t)
  have c4 : surfaceMap .marks x ω (r j) (P1830.startAt (P704.bareOf (x.primary.finite (r j) ω)) t) = _ := surface_point x ω (r j) _
  rw [c4, dist_comm] at c3
  rw [← Real.dist_eq]
  exact (u ((dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt c3 c2).trans_le (by linarith)))).le

end CriticalFK.P1888
#print axioms CriticalFK.P1888.mean_at
