import CriticalFK.P1844Raw
import CriticalFK.P560Reach

/-! P1844: start, jump and jump of a node of a limit tree have no rational ratio. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1844
open S48 S07 I01 P1153 P1160

/-- All paths of a typical fan. -/
theorem fan_ratio {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} [StandardBorelSpace Ω]
    [StandardBorelSpace Z] (h : IsFan Φ) {r : ℝ} (hr : r ≠ 0) : ∀ᵐ z ∂Φ.law, ∀ a, ¬ Ratio r (Φ.path z a).1 (Φ.path z a).2 := by
  have := P488.split_prob h.1
  have h1 := split_ratio hr
  rw [← (P488.path_law h.1).map_eq] at h1
  exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable
    ((P660.node_law h a).ae_le (ae_of_ae_map h.1.2.2.1.aemeasurable h1))

/-- Start or jump, jump, jump with the ratio r, for a path of a node. -/
def PathRatio (r : ℝ) (x : S12.SidePath) : Prop :=
  ∃ p : ℝ≥0 × ℝ≥0 × ℝ≥0, ((p.1 = 0 ∨ G x p.1 ≠ 0) ∧ G x p.2.1 ≠ 0 ∧ G x p.2.2 ≠ 0) ∧ (p.1 < p.2.1 ∧ p.2.1 < p.2.2) ∧
    (p.2.1 : ℝ) = p.1 + r * (p.2.2 - p.1)

theorem pathRatio_null {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (r : ℝ) {W : X → S12.SidePath} (hW : Measurable W) :
    NullMeasurableSet {x | PathRatio r (W x)} μ := by
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (Y := ℝ≥0 × ℝ≥0 × ℝ≥0) (E := {q | ((q.2.1 = 0 ∨ G (W q.1) q.2.1 ≠ 0) ∧ G (W q.1) q.2.2.1 ≠ 0 ∧
    G (W q.1) q.2.2.2 ≠ 0) ∧ (q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) ∧ (q.2.2.1 : ℝ) = q.2.1 + r * (q.2.2.2 - q.2.1)}) ?_
  have m1 : Measurable fun q : X × ℝ≥0 × ℝ≥0 × ℝ≥0 => q.2.1 := measurable_snd.fst
  have m2 : Measurable fun q : X × ℝ≥0 × ℝ≥0 × ℝ≥0 => q.2.2.1 := measurable_snd.snd.fst
  have m3 : Measurable fun q : X × ℝ≥0 × ℝ≥0 × ℝ≥0 => q.2.2.2 := measurable_snd.snd.snd
  have mG : ∀ f : X × ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0, Measurable f → MeasurableSet {q | G (W q.1) (f q) ≠ 0} := fun f hf =>
    ((P1311.G_measurable.comp ((hW.comp measurable_fst).prodMk hf)) (measurableSet_singleton 0)).compl
  exact (((m1 (measurableSet_singleton 0)).union (mG _ m1)).inter ((mG _ m2).inter (mG _ m3))).inter
    (((measurableSet_lt m1 m2).inter (measurableSet_lt m2 m3)).inter
      (measurableSet_eq_fun m2.coe_nnreal_real (m1.coe_nnreal_real.add ((m3.coe_nnreal_real.sub m1.coe_nnreal_real).const_mul r))))

/-- Change of the unit. -/
theorem limPath_ratio {v : CornerPath} (hv : CornerRegular v) {l : ℝ} (hl : 0 < l) {r : ℝ} (h : ¬ Ratio r v.1 v.2) :
    ¬ PathRatio r (P661.limPath v l) := by
  rintro ⟨⟨θ, σ, τ⟩, ⟨a1, a2, a3⟩, ⟨b1, b2⟩, c⟩
  dsimp only at a1 a2 a3 b1 b2 c
  have hc : 0 < Real.toNNReal l⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hl)
  have hJ : ∀ t, G (P661.limPath v l) t ≠ 0 → J v.2 (Real.toNNReal l⁻¹ * t) ∧ ((Real.toNNReal l⁻¹ * t : ℝ≥0) : ℝ≥0∞) < v.1 := fun t ht => by
    obtain ⟨n, b, hn⟩ := P1379.jump_of_ne hv ht
    have hj : IsJump v (Real.toNNReal l⁻¹ * t, b) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨n, hn⟩
    refine ⟨?_, hj.2.1⟩
    cases b
    exacts [.inl hj.2.2, .inr hj.2.2]
  refine h ⟨(Real.toNNReal l⁻¹ * θ, Real.toNNReal l⁻¹ * σ, Real.toNNReal l⁻¹ * τ),
    ⟨a1.imp (fun h => by rw [h, mul_zero]) fun h => (hJ θ h).1, (hJ σ a2).1, (hJ τ a3).1⟩,
    ⟨mul_lt_mul_of_pos_left b1 hc, mul_lt_mul_of_pos_left b2 hc, (hJ τ a3).2⟩, ?_⟩
  push_cast
  rw [c]; ring

/-- The property of a node which goes to the limit trees. -/
def NodeFree (e : ℝ × Part) : Prop := ∀ r : {r : ℚ // 0 < r}, ¬ PathRatio (r.1 : ℝ) e.2.2.2

theorem nodeFree_null (μ : Measure (ℝ × Part)) [SFinite μ] : NullMeasurableSet {e | NodeFree e} μ := by
  have e : {e | NodeFree e} = ⋂ r : {r : ℚ // 0 < r}, {e : ℝ × Part | PathRatio (r.1 : ℝ) e.2.2.2}ᶜ := by
    ext e; simp only [NodeFree, mem_ofPred_eq, mem_iInter, mem_compl_iff]
  rw [e]
  exact .iInter fun r => (pathRatio_null μ _ measurable_snd.snd.snd).compl

theorem fanAe_free : P1806.FanAe NodeFree := by
  intro Ω Z _ _ _ _ T Φ h
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have h1 : ∀ᵐ q ∂pairFanLaw Φ, ∀ (r : {r : ℚ // 0 < r}) s, ∀ a, ¬ Ratio (r.1 : ℝ) (Φ.path (q.2 s) a).1 (Φ.path (q.2 s) a).2 :=
    ae_all_iff.2 fun r => ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae
        (fan_ratio h (r := (r.1 : ℝ)) (by exact_mod_cast r.2.ne')))
  filter_upwards [P1376.typical_ae h, h1] with q hq h2 hr s a n d r
  exact limPath_ratio ((hq.pair s).1.regular a) (mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])) (h2 r s a)

/-- **No rational fraction between two different cuts without a mark is a jump time.** -/
theorem tree_ratio (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : P560.Kind p) : ∀ᵐ ω ∂p.law, ∀ a v, (p.limit ω).tree a = .inr v → ∀ θ θ' : ℝ≥0, (θ = 0 ∨ G (path v) θ ≠ 0) →
      (θ' = 0 ∨ G (path v) θ' ≠ 0) → θ ≠ θ' → ∀ r : ℚ, 0 < r → r < 1 → ∀ σ : ℝ≥0, (σ : ℝ) = θ + r * ((θ' : ℝ) - θ) → G (path v) σ = 0 := by
  have h : ∀ᵐ ω ∂p.law, ∀ a, NodeFree (val (p.limit ω) a) := by
    rcases hp with hp | ⟨n, hp⟩
    exacts [P1806.raw_has fanAe_free (fun _ _ => nodeFree_null _) h1 h3 hp, P1806.exact_has fanAe_free (fun _ _ => nodeFree_null _) h1 h3 hp]
  filter_upwards [h] with ω hω a v hv
  have hf := hω a
  unfold val at hf
  rw [hv] at hf
  have key : ∀ θ θ' : ℝ≥0, (θ = 0 ∨ G (path v) θ ≠ 0) → (θ' = 0 ∨ G (path v) θ' ≠ 0) → θ < θ' → ∀ r : ℚ, 0 < r → r < 1 → ∀ σ : ℝ≥0,
      (σ : ℝ) = θ + r * ((θ' : ℝ) - θ) → G (path v) σ = 0 := by
    intro θ θ' g g' hlt r r0 r1 σ hσ
    by_contra hG
    have r0' : (0 : ℝ) < r := by exact_mod_cast r0
    have r1' : (r : ℝ) < 1 := by exact_mod_cast r1
    have hlt' : (0 : ℝ) < (θ' : ℝ) - θ := sub_pos.2 (NNReal.coe_lt_coe.2 hlt)
    refine hf ⟨r, r0⟩ ⟨(θ, σ, θ'), ⟨g, hG, g'.resolve_left (zero_le.trans_lt hlt).ne'⟩, ⟨?_, ?_⟩, hσ⟩
    · refine NNReal.coe_lt_coe.1 ?_
      dsimp only
      rw [hσ]; nlinarith [mul_pos r0' hlt']
    · refine NNReal.coe_lt_coe.1 ?_
      dsimp only
      rw [hσ]; nlinarith [mul_pos (sub_pos.2 r1') hlt']
  intro θ θ' g g' hne r r0 r1 σ hσ
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key θ θ' g g' hlt r r0 r1 σ hσ
  · refine key θ' θ g' g hlt (1 - r) (by linarith) (by linarith) σ ?_
    rw [hσ]; push_cast; ring

end CriticalFK.P1844
#print axioms CriticalFK.P1844.tree_ratio
