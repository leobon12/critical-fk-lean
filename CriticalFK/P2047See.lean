import CriticalFK.P2047Goals
import CriticalFK.P2047Read
import CriticalFK.P2046Units

/-! P2047: that a hint fits is a Borel condition on the marked reading, and it does not depend on the unit (`Readable`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856 P593
open P1294 (RankedJump jumpSize)

/-! ### Borel -/

/-- Only rational times are needed. -/
theorem soon_iff (w : S12.SidePath) (x y : ℝ) : Soon w x y ↔ ∃ T : ℚ, ((Real.toNNReal T : ℝ≥0) : ℝ) ≤ y ∧ ∃ k, Kid w (Real.toNNReal T) k x := by
  constructor
  · rintro ⟨T, h1, s, h2, h3, h4, h5⟩
    obtain ⟨T', t1, t2⟩ := rat_between (ENNReal.coe_lt_coe.2 h2)
    have t1 := ENNReal.coe_lt_coe.1 t1
    have t2 := ENNReal.coe_lt_coe.1 t2
    exact ⟨T', (NNReal.coe_le_coe.2 t2.le).trans h1, _, (kid_iff w _ _ _).2 ⟨s, (ranked_iff_big w).2 ⟨t1, h4 ▸ h3, rfl,
      fun r hr he => h5 r (hr.trans t2) (he.trans h4)⟩, h4⟩⟩
  · rintro ⟨T, h1, k, h2⟩
    obtain ⟨s, h3, h4⟩ := (kid_iff w _ _ _).1 h2
    obtain ⟨h5, h6, -, h7⟩ := (ranked_iff_big w).1 h3
    exact ⟨_, h1, s, h5, h4 ▸ h6, h4, fun r hr he => h7 r hr (he.trans h4.symm)⟩

theorem soon_measurable {α : Type} [MeasurableSpace α] {w : α → S12.SidePath} {x y : α → ℝ} (hw : Measurable w) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => Soon (w a) (x a) (y a) := by
  simp only [soon_iff]
  exact .exists fun T => .and (P2046.le_prop measurable_const hy) (.exists fun k => measurableSet_setOfPred.1 ((hw.prodMk hx) (measurable_kid _ k)))

theorem before_measurable (r e : ℕ) (u : ℚ) : Measurable fun v : View => Before v r e u := by
  refine soon_measurable ((measurable_pi_apply r).comp measurable_snd.fst.fst.snd) ?_ (measurable_const.mul ?_)
  · exact P1295.continuous_nodePerim.measurable.comp ((measurable_pi_apply []).comp ((measurable_pi_apply e).comp measurable_snd.fst.snd.snd))
  · have h : Measurable fun p : ℕ × (ℕ → ℝ) => p.2 (dimOf p.1 + r) :=
      measurable_from_prod_countable_right fun n => measurable_pi_apply (dimOf n + r)
    exact h.comp (measurable_fst.prodMk measurable_snd.fst.fst.fst)

theorem within_measurable (q : ℕ × ℚ × ℚ) (B : RationalBall) : Measurable fun v : View => P2046.Within (v.2.2 q) B :=
  .forall fun i => .imp measurable_const ((measurable_of_countable fun b : Bool => b = false).comp
    ((measurable_pi_apply i).comp ((measurable_pi_apply q).comp measurable_snd.snd)))

theorem number_prop (p : ℕ → Prop) : Measurable fun v : View => p v.1 := (measurable_of_countable p).comp measurable_fst

theorem marked_measurable (M k t : ℕ) (q : Mark) : Measurable fun v : View => Marked v M k t q := by
  obtain ⟨B, _ | ⟨⟨u₀, u₁⟩, e, B'⟩⟩ := q
  · exact within_measurable _ _
  · have hb := before_measurable
    exact .and (number_prop fun ν => Late ν e) (.exists fun r => .and (number_prop fun ν => P2138.placeIn (P2138.kindsOf ν) 1 r = some k)
      (.and measurable_const (.and measurable_const (.and (.exists fun u => .and measurable_const (.not (hb r e u)))
        (.and (.exists fun u => .and measurable_const (hb r e u)) (.forall fun u => .forall fun u' => .imp measurable_const (.imp measurable_const
          (.imp measurable_const (.and (.imp (.not (hb r e u')) (within_measurable _ _)) (.imp (hb r e u) (within_measurable _ _)))))))))))

theorem fits_measurable (n : ℕ) (h : Hint) : MeasurableSet {v | Fits n h v} := by
  refine measurableSet_setOfPred.2 ?_
  have e : (fun v => Fits n h v) = fun v : View => (0 < h.2.1 ∧ Late v.1 h.1 ∧
      (∀ k κ d, (P2138.kindsOf v.1)[k]? = some (some (κ,d)) → Long κ → ∀ t < h.2.1, ∃ q, ((k,t),q) ∈ h.2.2) ∧
      ∀ a ∈ h.2.2, a.1.2 < h.2.1 ∧ ∃ κ d, (P2138.kindsOf v.1)[a.1.1]? = some (some (κ,d)) ∧ Long κ) ∧
      ∀ a : (ℕ × ℕ) × Mark, a ∈ h.2.2 → Marked v h.2.1 a.1.1 a.1.2 a.2 ∧ ∀ B ∈ a.2.balls, 0 < B.2.2 ∧ (4 * B.2.2 : ℝ) ≤ 1 / (n + 1) := by
    funext v
    exact propext ⟨fun a => ⟨⟨a.parts, a.ends, a.full, a.kind⟩, a.good⟩, fun ⟨⟨a1, a2, a3, a4⟩, a5⟩ => ⟨a1, a2, a3, a4, a5⟩⟩
  change Measurable fun v => Fits n h v
  rw [e]
  exact .and (number_prop fun ν => 0 < h.2.1 ∧ Late ν h.1 ∧
      (∀ k κ d, (P2138.kindsOf ν)[k]? = some (some (κ,d)) → Long κ → ∀ t < h.2.1, ∃ q, ((k,t),q) ∈ h.2.2) ∧
      ∀ a ∈ h.2.2, a.1.2 < h.2.1 ∧ ∃ κ d, (P2138.kindsOf ν)[a.1.1]? = some (some (κ,d)) ∧ Long κ)
    (.forall fun a => .imp measurable_const (.and (marked_measurable _ _ _ _) measurable_const))

/-! ### Units -/

theorem soon_convert {r : ℝ} (hr : 0 < r) (w : S12.SidePath) (x y : ℝ) : Soon (convertPath r w) (r⁻¹ * x) (y / r) ↔ Soon w x y := by
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  have hρr : ((Real.toNNReal r : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr.le
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  have back (t : ℝ≥0) : Real.toNNReal r * ((Real.toNNReal r)⁻¹ * t) = t := mul_inv_cancel_left₀ hρ.ne' t
  unfold Soon
  simp only [P1786.jumpSize_convert hr, mul_right_inj' hi.ne', mul_pos_iff_of_pos_left hi]
  constructor
  · rintro ⟨T, h1, s, h2, h3, h4, h5⟩
    refine ⟨Real.toNNReal r * T, ?_, _, mul_lt_mul_of_pos_left h2 hρ, h3, h4, fun q hq he => ?_⟩
    · rw [NNReal.coe_mul, hρr]; rwa [le_div_iff₀ hr, mul_comm] at h1
    · rw [← back q] at he ⊢
      rw [h5 _ (by rwa [inv_mul_lt_iff₀ hρ]) he]
  · rintro ⟨T, h1, s, h2, h3, h4, h5⟩
    refine ⟨(Real.toNNReal r)⁻¹ * T, ?_, (Real.toNNReal r)⁻¹ * s, mul_lt_mul_of_pos_left h2 (inv_pos.2 hρ), h3, by rwa [back], fun q hq he => ?_⟩
    · rw [NNReal.coe_mul, NNReal.coe_inv, hρr, inv_mul_eq_div]; gcongr
    · rw [← h5 _ (by rwa [lt_inv_mul_iff₀ hρ] at hq) he, inv_mul_cancel_left₀ hρ.ne']

theorem before_convert {r : ℝ} (hr : 0 < r) (σ : LocalSignature) (k e : ℕ) (u : ℚ) :
    Before (view (convertSignature r σ)) k e u ↔ Before (view σ) k e u := by
  have h1 : sizeAt (view (convertSignature r σ)) e = r⁻¹ * sizeAt (view σ) e := P1783.perim_convert hr (σ.2.1.2.2 e) []
  have h2 : (u : ℝ) * timeAt (view (convertSignature r σ)) k = (u * timeAt (view σ) k) / r := (mul_div_assoc _ _ _).symm
  unfold Before
  rw [h1, h2]
  exact soon_convert hr _ _ _

theorem fits_convert (r : ℝ) (hr : 0 < r) (n : ℕ) (h : Hint) (σ : LocalSignature) : Fits n h (view (convertSignature r σ)) ↔ Fits n h (view σ) := by
  have hm (M k t : ℕ) (q : Mark) : Marked (view (convertSignature r σ)) M k t q ↔ Marked (view σ) M k t q := by
    obtain ⟨B, _ | ⟨⟨u₀, u₁⟩, e, B'⟩⟩ := q
    · exact Iff.rfl
    · unfold Marked
      simp only [before_convert hr]
      exact Iff.rfl
  constructor
  · exact fun a => ⟨a.parts, a.ends, a.full, a.kind, fun q hq => ⟨(hm _ _ _ _).1 (a.good q hq).1, (a.good q hq).2⟩⟩
  · exact fun a => ⟨a.parts, a.ends, a.full, a.kind, fun q hq => ⟨(hm _ _ _ _).2 (a.good q hq).1, (a.good q hq).2⟩⟩

/-! ### Reading -/

theorem seen_read (h : Base) (C : Case) : ∃ R : MarkedReading → View, Measurable R ∧
    ∀ᵐ s ∂allChartMeasure C.x.primary C.c, seen C s = R (markedReading C.x C.T s) := by
  obtain ⟨G, mG, hG⟩ := P2046.cut_read h.1 h.2.1 C.blocks C.sep
  choose W mW hW using fun q : ℕ × ℚ × ℚ => part_read h C.blocks.1 C.sep C.b C.g q.1 q.2.1 q.2.2
  have mE := (P599.entryData_measurable C.c C.b).comp mG
  refine ⟨fun r => (localNumber ⟨C.c,C.b⟩,entryData C.c C.b (G r.1),fun q l =>
      decide (∃ i', ballUnion i' ⊆ P701.affineSphere C.z C.a '' ballUnion l ∧ W q r.1 i' = true)), ?_, ?_⟩
  · refine measurable_const.prodMk ((mE.comp measurable_fst).prodMk (measurable_pi_iff.2 fun q => ?_))
    have h1 : Measurable fun r : MarkedReading => P1625.movedPlaces C.z C.a (fun _ => W q r.1) 0 :=
      (measurable_pi_apply 0).comp ((P1625.movedPlaces_measurable C.z C.a).comp (measurable_pi_iff.2 fun _ => (mW q).comp measurable_fst))
    exact h1
  · filter_upwards [hG, ae_all_iff.2 hW] with s a1 a2
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change entryData C.c C.b (C.L.cut C.c s) = _
      rw [a1]; rfl
    · funext q l
      change decide (∃ i', ballUnion i' ⊆ P701.affineSphere C.z C.a '' ballUnion l ∧
        P1856.blockPlaces C.g C.x C.c C.b s (Encodable.encode (Sum.inr (q.1,q.2.1,q.2.2) : RefineCode)) i' = true) = _
      rw [a2 q]; rfl

theorem readable : Readable := ⟨fits_measurable, fits_convert, seen_read⟩

end CriticalFK.P2047
#print axioms CriticalFK.P2047.readable
