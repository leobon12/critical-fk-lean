import CriticalFK.P1856Finer

/-! P1856: the reader. Its value is the upper limit, over smaller and smaller buffers, of the numbers in the slots of the visible tests. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01 P705

def finalValue (see : ℕ → ℕ → Set (LocalSignature × BlockPayload)) (l q : ℕ) (e : Bool) (v : LocalSignature × BlockPayload) : ℝ≥0∞ :=
  ⨅ K₀, ⨆ (k) (m) (_ : v ∈ visible see q (K₀ + k) m), (v.2.1 (place m l (if e then 1 else 0))).2.2.2

def finalReader (see : ℕ → ℕ → Set (LocalSignature × BlockPayload)) (K : Set ℂ) (v : LocalSignature × BlockPayload) :
    SurfaceProfiles := fun l q =>
  let p := finalValue see l (supportCoordinate K q) false v
  let d := finalValue see l (supportCoordinate K q) true v
  ((p,p),(d,d))

variable {see : ℕ → ℕ → Set (LocalSignature × BlockPayload)} {rule : ℕ → ℕ → Data × BlockSeeds → List Entry}

theorem number_measurable (i : ℕ) : Measurable fun v : LocalSignature × BlockPayload => (v.2.1 i).2.2.2 :=
  ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).snd.snd.snd

theorem visible_measurable (h : Finds see rule) (q k m : ℕ) : MeasurableSet (visible see q k m) :=
  (MeasurableSet.const _).inter ((h.seeBorel _ _).inter (number_measurable _ measurableSet_Ioi))

theorem finalReader_measurable (h : Finds see rule) (K : Set ℂ) : Measurable (finalReader see K) := by
  have h1 (l q : ℕ) (e : Bool) : Measurable (finalValue see l q e) := by
    refine .iInf fun K₀ => .iSup fun k => .iSup fun m => ?_
    have h3 : (fun v : LocalSignature × BlockPayload => ⨆ (_ : v ∈ visible see q (K₀ + k) m),
        (v.2.1 (place m l (if e then 1 else 0))).2.2.2) =
        (visible see q (K₀ + k) m).indicator fun v => (v.2.1 (place m l (if e then 1 else 0))).2.2.2 := by
      funext v
      by_cases hv : v ∈ visible see q (K₀ + k) m <;> simp [hv]
    rw [h3]
    exact (number_measurable _).indicator (visible_measurable h q _ m)
  exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun q =>
    ((h1 l _ false).prodMk (h1 l _ false)).prodMk ((h1 l _ true).prodMk (h1 l _ true))

theorem finalReader_units (h : Finds see rule) (K : Set ℂ) (r : ℝ) (hr : 0 < r) (σ : LocalSignature) (u : BlockPayload) :
    finalReader see K (convertSignature r σ,convertPayload r u) = finalReader see K (σ,u) := by
  have h0 (q k m : ℕ) : (convertSignature r σ,convertPayload r u) ∈ visible see q k m ↔ (σ,u) ∈ visible see q k m :=
    and_congr Iff.rfl (and_congr (h.units r hr _ _ σ u) Iff.rfl)
  have h1 (l q : ℕ) (e : Bool) : finalValue see l q e (convertSignature r σ,convertPayload r u) = finalValue see l q e (σ,u) := by
    simp only [finalValue, h0]
    rfl
  funext l q
  simp only [finalReader, h1]

namespace Case
variable (C : Case)

/-- If K is protected, then so are the zones of small buffers of every test with support in K. -/
theorem protects_zone {K : Set ℂ} (hK : IsCompact K) {q : ℕ} (hq : testSupport q ⊆ K) {s : C.Ω × MosaicMarks} (hs : s ∈ C.Protects K) :
    ∀ᶠ k in atTop, Good q k ∧ s ∈ C.Protects (Zone q k) := by
  obtain ⟨⟨O, hO, h1, h2⟩, O', hO', h3, h4⟩ := hs
  have hc : Continuous fun w : ℂ => C.z + C.a * w := by fun_prop
  filter_upwards [P556.buffers_near (c := (testCode q).2.1) hK ((hO.inter hO').preimage hc)
    (fun w hw => ⟨h1 ⟨w, hw, rfl⟩, h3 ⟨w, hw, rfl⟩⟩) hq] with k hk
  have h5 : closure (tests q k).confinement ⊆ closedRegion (testCode q).2.1 (slack k) :=
    closure_minimal (iUnion₂_mono fun v _ => Metric.ball_subset_closedBall) (closedRegion_compact _ _).isClosed
  have h6 : (fun w => C.z + C.a * w) '' Zone q k ⊆ O ∩ O' := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, he⟩ := hk (h5 hw)
    rw [← OnePoint.coe_injective he]
    exact hu
  exact ⟨(h5.trans hk).trans (image_subset_range _ _), ⟨O, hO, h6.trans inter_subset_left, h2⟩,
    O', hO', h6.trans inter_subset_right, h4⟩

theorem values_measurable (e : Bool) (l q k j : ℕ) :
    Measurable fun s : C.Ω × MosaicMarks => P595.side e (surfaceValues C.g C.x C.T j s.1 l q k) := by
  have h1 : Measurable fun s : C.Ω × MosaicMarks => surfaceValues C.g C.x C.T j s.1 l q k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply q).comp ((measurable_pi_apply l).comp
      (((C.blocks.2.2.1 C.g).1 j).comp measurable_fst)))
  cases e
  · simpa [P595.side] using h1.fst
  · simpa [P595.side] using h1.snd

/-- The number which has to be read: one component of the moved profile. -/
abbrev goal (q l : ℕ) (e : Bool) : MarkedReading → ℝ≥0∞ := P595.target C.g C.z C.a q l e

/-- The profile of a test, as lower limit. -/
theorem profile_low (l q' : ℕ) (e : Bool) (s : C.Ω × MosaicMarks) :
    (if e then ((markedReading C.x C.T s).2 C.g l q').2.1 else ((markedReading C.x C.T s).2 C.g l q').1.1) =
      ⨆ k', liminf (fun j => P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k')) atTop := by cases e <;> rfl

/-- The profile of a test, as upper limit. -/
theorem profile_high (l : ℕ) (e : Bool) : ∀ᵐ s ∂C.law, ∀ q',
    (⨆ k', limsup (fun j => P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k')) atTop) =
      if e then ((markedReading C.x C.T s).2 C.g l q').2.1 else ((markedReading C.x C.T s).2 C.g l q').1.1 := by
  have h1 : ∀ᵐ s ∂C.law, ∀ a q, (surfaceProfiles C.g C.x C.T s.1 a q).1.1 = (surfaceProfiles C.g C.x C.T s.1 a q).1.2 ∧
      (surfaceProfiles C.g C.x C.T s.1 a q).2.1 = (surfaceProfiles C.g C.x C.T s.1 a q).2.2 :=
    Measure.quasiMeasurePreserving_fst.ae (C.blocks.2.2.1 C.g).2.2.2
  filter_upwards [h1] with s hs q'
  cases e
  · exact ((hs l q').1).symm
  · exact ((hs l q').2).symm

theorem value_eq (hF : C.F = stageReaders (reading rule) C.T) (hE : C.Exact) (hs : C.Settles) (hT : ∀ e, Transfers e)
    (hf : Finds see rule) {K : Set ℂ} (hK : IsCompact K) {q : ℕ} (hq : testSupport q ⊆ K) (l : ℕ) (e : Bool) (bound : ℕ) :
    ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), s ∈ C.Protects K →
      finalValue see l q e (C.sight s) = C.goal q l e (markedReading C.x C.T s) := by
  have hS := C.stable hF bound
  have := (P1290.nice_joint C.c).bo
  have := (P1290.nice_joint C.c).pm
  let f : ℕ → BlockJoint C.c → ℝ≥0∞ := fun m => slotOf C.b (place m l (if e then 1 else 0))
  have hfc (m : ℕ) : Continuous (f m) := slotOf_continuous _ _
  have hY : Measurable (C.goal q l e) := P595.target_measurable _ _ _ _ _ _
  have hup := ae_restrict_of_ae (s := stableChartEvent C.x.primary C.c bound) (C.profile_high l e)
  have hupper : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ k m, s ∈ C.Seen see q k m →
      f m (C.limitAt s) ≤ C.goal q l e (markedReading C.x C.T s) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun m => ?_
    obtain ⟨q', k', hi, h1⟩ := C.below_secure hF hs hf q k m l e bound
    refine hS.upper hY (hfc m) (fun j => (C.values_measurable e l q' k' j).aemeasurable) h1 ?_
    filter_upwards [hup] with s hs
    exact (le_iSup (fun k' => limsup (fun j => P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k')) atTop) k').trans
      ((hs q').le.trans (le_iSup₂ (f := fun q' (_ : TestInto C.z C.a (testCode q) (testCode q')) =>
        if e then ((markedReading C.x C.T s).2 C.g l q').2.1 else ((markedReading C.x C.T s).2 C.g l q').1.1) q' hi))
  have hfine : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), s ∈ C.Protects K →
      ∃ k₀, ∀ k ≥ k₀, ∃ m, s ∈ C.Seen see q k m := by
    have h1 : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ k, 1 ≤ k ∧ Good q k →
        s ∈ C.Protects (Zone q k) → ∃ m, C.sight s ∈ visible see q k m := by
      refine ae_all_iff.2 fun k => ?_
      by_cases hk : 1 ≤ k ∧ Good q k
      · filter_upwards [C.finer hF hE hs hT hf hk.1 hk.2 bound] with s h _ using h
      · exact Eventually.of_forall fun s h => absurd h hk
    filter_upwards [h1] with s h1 hp
    obtain ⟨k₀, h2⟩ := eventually_atTop.1 (C.protects_zone hK hq hp)
    refine ⟨max k₀ 1, fun k hk => ?_⟩
    obtain ⟨h3, h4⟩ := h2 k ((le_max_left _ _).trans hk)
    obtain ⟨m, hm⟩ := h1 k ⟨(le_max_right _ _).trans hk, h3⟩ h4
    exact ⟨m, h4, hm⟩
  have hlower : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ K₀, s ∈ C.Protects K →
      C.goal q l e (markedReading C.x C.T s) ≤ ⨆ (k) (m) (_ : s ∈ C.Seen see q (K₀ + k) m), f m (C.limitAt s) := by
    refine ae_all_iff.2 fun K₀ => hS.lower hY hfc
      (W := fun i j s => if TestInto C.z C.a (testCode q) (testCode i.unpair.1) then
        P595.side e (surfaceValues C.g C.x C.T j s.1 l i.unpair.1 i.unpair.2) else 0)
      (V := fun m k => C.Seen see q (K₀ + k) m) (Prot := C.Protects K) (fun i j => ?_) (fun i => ?_) ?_
      (Eventually.of_forall fun s => ?_)
    · by_cases hi : TestInto C.z C.a (testCode q) (testCode i.unpair.1)
      · simpa only [hi, ite_true] using (C.values_measurable e l _ _ j).aemeasurable
      · simpa only [hi, ite_false] using aemeasurable_const
    · by_cases hi : TestInto C.z C.a (testCode q) (testCode i.unpair.1)
      · obtain ⟨k₁, hk⟩ := C.above_secure hF hs hf hi i.unpair.2 l e bound
        refine ⟨k₁, fun k hk' m => ?_⟩
        simp only [hi, ite_true]
        exact hk (K₀ + k) (by omega) m
      · refine ⟨0, fun k _ m => ?_⟩
        simpa only [hi, ite_false, not_lt_zero, ofPred_false] using P595.secure_empty _
    · filter_upwards [hfine] with s h hp
      obtain ⟨k₀, hk⟩ := h hp
      exact ⟨k₀, fun k hk' => hk (K₀ + k) (by omega)⟩
    · refine iSup₂_le fun q' hi => ?_
      rw [C.profile_low]
      refine iSup_le fun k' => le_iSup_of_le (Nat.pair q' k') ?_
      simp only [Nat.unpair_pair, hi, ite_true, le_refl]
  filter_upwards [hupper, hlower] with s h1 h2 hp
  refine le_antisymm ?_ (le_iInf fun K₀ => (h2 K₀ hp).trans ?_)
  · obtain ⟨K₀, h3⟩ := eventually_atTop.1 (C.protects_zone hK hq hp)
    exact iInf_le_of_le K₀ (iSup_le fun k => iSup_le fun m => iSup_le fun hm => h1 (K₀ + k) m ⟨(h3 _ (by omega)).2, hm⟩)
  · exact iSup_mono fun k => iSup_mono fun m => iSup_mono' fun hm => ⟨hm.2, le_rfl⟩

end Case
end CriticalFK.P1856
