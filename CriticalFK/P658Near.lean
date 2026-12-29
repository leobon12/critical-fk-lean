import CriticalFK.P658Contracts
import CriticalFK.P492Resolve

/-! Elementary tolerance and same-frame reductions used by both plan goals. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P658
open S48

theorem peelingTime_nat_nonneg (k : ℕ) : 0 ≤ F05.peelingTime (k : ℝ) := by
  by_cases hk : k = 0
  · subst k
    simp [F05.peelingTime]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  exact div_nonneg
    (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (Nat.cast_nonneg k))
    (Real.log_nonneg hk1)

theorem pathNearLate_mono {ε δ : ℝ} (hεδ : ε ≤ δ) {k b w v}
    (h : PathNearLate ε k b w v) : PathNearLate δ k b w v := by
  obtain ⟨⟨t, ht, htime, hper, l, hpath, hlate⟩, hlife⟩ := h
  refine ⟨⟨t, ht, htime.trans_le hεδ, hper.trans_le hεδ, l, ?_, ?_⟩,
    hlife.trans_le hεδ⟩
  · intro u hu
    exact ⟨(hpath u hu).1.trans_le hεδ, (hpath u hu).2.trans_le hεδ⟩
  · intro i c hi hc
    exact (hlate i c hi hc).trans_le
      (mul_le_mul_of_nonneg_right hεδ (Nat.cast_nonneg k))

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
variable {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem entryNear_mono {ε δ : ℝ} (hεδ : ε ≤ δ) {k : ℕ}
    {x : I01.FiniteSample k} {c : I01.FanCaller (ST1.representative x.1.1)}
    {z : Z} {a : List ℕ} {j : ℕ} (h : EntryNear Φ ε x c z a j) :
    EntryNear Φ δ x c z a j := by
  intro hstart
  obtain ⟨t, ht, hplace⟩ := h hstart
  refine ⟨t, ht, ?_⟩
  split_ifs at hplace ⊢ with heligible
  · exact ⟨hplace.1, hplace.2.trans_le hεδ⟩
  · exact hplace

/-- Reassemble every numeric clause, including entries and lifetime, in
the frame whose area and whole-cell estimates were supplied by gluing. -/
theorem callerNear_of_numbers {ε P unit : ℝ} {k : ℕ}
    {x : I01.FiniteSample k} {c : I01.FanCaller (ST1.representative x.1.1)}
    {place : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere}
    {emb : ℂ → ST3.Sphere} {z : Z} {a : List ℕ} {p : Prop}
    (h : Numbers Φ ε P x c z a p)
    (ha : |unit * S03.diskVolume c.disk.filling.2 -
      Φ.size z a ^ 2 * (T.disk (Φ.node z a)).totalArea| < ε)
    (hc : ∀ u ∈ c.disk.cell, ∃ v ∈ Metric.closedBall (0 : ℂ) 1,
      dist (place u) (emb (Φ.view z a v)) < ε) :
    CallerNear Φ ε P unit 1 x place emb c z a p := by
  obtain ⟨hl, hf, hp, hr, hs, ht, he, hw⟩ := h
  refine ⟨?_, ?_, hc, hf, hp, hr, hs, ht, he, hw⟩
  · simpa only [one_mul] using hl
  · simpa only [one_mul] using ha

theorem fits_mono {ε δ : ℝ} (hεδ : ε ≤ δ) {k w}
    (h : Fits Φ ε k w) : Fits Φ δ k w := by
  cases w with
  | none => exact h
  | some w =>
    obtain ⟨hi, hj, p, hp, hlo, hhi⟩ := h
    exact ⟨hi, hj, p, hp, hlo.trans_le hεδ, hhi.trans_le hεδ⟩

theorem callerNear_mono {ε δ P unit r : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ)
    {k : ℕ} {x : I01.FiniteSample k}
    {place : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere}
    {emb : ℂ → ST3.Sphere} {c : I01.FanCaller (ST1.representative x.1.1)}
    {z : Z} {a : List ℕ} {p q : Prop} (hqp : q → p)
    (h : CallerNear Φ ε P unit r x place emb c z a p) :
    CallerNear Φ δ P unit r x place emb c z a q := by
  obtain ⟨hl, ha, hc, hf, hp, hr, hs, ht, he, hw⟩ := h
  refine ⟨hl.trans_le hεδ, ha.trans_le hεδ, ?_, hf, hp, hr,
    hs.trans_le hεδ, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, huv⟩ := hc u hu
    exact ⟨v, hv, huv.trans_le hεδ⟩
  · intro j hj
    exact (ht j (hj.trans_le (one_div_le_one_div_of_le hε hεδ))).trans_le hεδ
  · intro j hj
    exact entryNear_mono hεδ (he j (hj.trans_le (one_div_le_one_div_of_le hε hεδ)))
  · intro hq
    exact pathNearLate_mono hεδ (hw (hqp hq))

theorem callersNear_mono {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ)
    {d e : ℕ} (hed : e ≤ d) {w : Window} {x : FanInput} {F : Frame x.1} {z : Z}
    (h : CallersNear Φ w d ε x F z) : CallersNear Φ w e δ x F z := by
  intro a ha hlabels
  obtain ⟨c, hc, hn⟩ := h a (ha.trans hed)
    (fun i hi => (hlabels i hi).trans_le (one_div_le_one_div_of_le hε hεδ))
  exact ⟨c, hc, callerNear_mono hε hεδ (fun hlt => hlt.trans_le hed) hn⟩

theorem fanNear_mono {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ)
    {w d x z} (h : FanNear Φ w d ε x z) : FanNear Φ w d δ x z := by
  obtain ⟨F, hF, hs, hc⟩ := h
  exact ⟨F, hF, P492.spatialNear_mono hεδ hs, callersNear_mono hε hεδ le_rfl hc⟩

theorem approaches_subseq {k : ℕ → ℕ} {w : ℕ → Window}
    (h : Approaches Φ k w) {r : ℕ → ℕ} (hr : StrictMono r) :
    Approaches Φ (k ∘ r) (w ∘ r) := by
  refine ⟨h.1.comp hr.tendsto_atTop, fun n => fits_mono ?_ (h.2 (r n))⟩
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right (hr.id_le n) 1

/-- The geometry contract passes from a fine FanNear witness to FanFull
without making another choice of frame. -/
theorem full_of_resolvesAt {z : Z} (h : ResolvesAt Φ z) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, d ≤ D ∧ ∃ δ > 0, ∃ N : ℕ,
      ∀ x : FanInput, N ≤ x.1.1 → FanNear Φ none D δ x z → FanFull Φ d ε x z := by
  obtain ⟨D, hd, δ, hδ, N, hN⟩ := h d ε hε
  refine ⟨D, hd, δ, hδ, N, ?_⟩
  intro x hx hn
  obtain ⟨F, hF, hs, hc⟩ := hn
  obtain ⟨hs', ha', hc'⟩ := hN x hx F hF hs hc
  exact ⟨F, hF, hs', ha', hc'⟩

#print axioms pathNearLate_mono
#print axioms entryNear_mono
#print axioms callerNear_of_numbers
#print axioms fanNear_mono
#print axioms approaches_subseq
#print axioms full_of_resolvesAt
end CriticalFK.P658
