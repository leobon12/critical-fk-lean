import CriticalFK.P567Effect

/-! P567: the choice of the recipe on a successful shell, and the saving of almost every output (pp.166--167). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P567
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- One local law for every label; at labels which are not `Able` nothing succeeds. -/
theorem laws (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (c₁ : ℝ≥0) (r : CapShape) (a A e p : ℝ) (l : ℤ) :
    ∃ χ : S15.LocalPair nest → ℝ≥0∞, Measurable χ ∧ (Able x ξ D c₁ r a A e p l →
      ENNReal.ofReal p ≤ ∫⁻ F, χ (S15.zoomPair nest 10 1 0 F.1 F.2) ∂fieldLaw x) ∧ (∀ v, χ v ≤ 1) ∧
      ∀ s : S15.Shell, 0 < s.radius → s.label = l → MarkFree (Metric.closedBall s.center (8 * s.radius)) →
        ∃ E : Fin r.bins → Set (OrdinaryFieldSample Ω), (∀ k, MeasurableSet (E k)) ∧
          (∀ᵐ F ∂fieldLaw x, ordinaryGivenFields x F (⋃ k, E k) =
            χ (S15.zoomPair nest s.center s.radius (l * Real.log 2) F.1 F.2)) ∧
          ∀ k, ∀ ω ∈ E k, PlacedShortcut x ξ D c₁ r a A e s k ω := by
  by_cases h : Able x ξ D c₁ r a A e p l
  · obtain ⟨χ, h1, h2, h3, h4⟩ := h
    exact ⟨χ, h1, fun _ => h3, h2, h4⟩
  · exact ⟨fun _ => 0, measurable_const, fun h' => absurd h' h, fun _ => zero_le_one, fun s _ _ _ =>
      ⟨fun _ => ∅, fun _ => MeasurableSet.empty, by simp, fun k ω hω => absurd hω (notMem_empty ω)⟩⟩

/-- The compartments of a mark-free shell are mark-free. -/
theorem sub_free {c : S15.GridCode} (hc : Safe c) {z : ℂ} {s : ℝ}
    (hz : Metric.closedBall z (8 * s) ⊆ ring) (m : ℕ) :
    MarkFree (Metric.closedBall (sub (actualShell c) z s m).center (8 * (sub (actualShell c) z s m).radius)) := by
  have hr := P1450.radius_pos c
  have h4 : shellGeometry.enlargement = 4 := by norm_num [shellGeometry]
  have hsub : Metric.closedBall (sub (actualShell c) z s m).center (8 * (sub (actualShell c) z s m).radius) ⊆
      Metric.closedBall (actualShell c).center (shellGeometry.enlargement * (actualShell c).radius) := by
    intro v hv
    have hne : ((actualShell c).radius : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h1 : (v - (actualShell c).center) / (actualShell c).radius ∈ Metric.closedBall z (8 * s) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hv ⊢
      have e : (v - (actualShell c).center) / (actualShell c).radius - z =
          (v - (sub (actualShell c) z s m).center) / (actualShell c).radius := by
        simp only [sub, place]; field_simp; ring
      rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]
      refine hv.trans (le_of_eq ?_)
      change 8 * ((actualShell c).radius * s) = _
      ring
    have h2 := (hz h1).2
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr] at h2
    rw [Metric.mem_closedBall, dist_eq_norm, h4]
    exact h2.le
  exact ⟨isCompact_closedBall _ _, fun h => hc.2.1 (hsub h), fun h => hc.2.2 (hsub h)⟩

theorem place_sub (c : S15.Shell) (z : ℂ) (s : ℝ) (m : ℕ) (V : Set ℂ) :
    place c '' ((fun w => z + s * w) '' V) = place (sub c z s m) '' V := by
  rw [image_image]
  refine image_congr fun w _ => ?_
  simp only [place, sub]; push_cast; ring

/-- What holds for almost all fields holds under the law with proposals. -/
theorem lift_ae [StandardBorelSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {P : FieldPair → Prop}
    (h : ∀ᵐ F ∂fieldLaw x, P F) : ∀ᵐ ω ∂ordinaryProposalLaw x, P (ordinaryFields x ω.1) :=
  P570.field_ae hx (ae_of_ae_map (P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1).aemeasurable h)

/-- On a successful shell the recipe is chosen by the fields and by one successful proposal; almost every output saves. -/
theorem shell_effect [StandardBorelSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    (hpool : ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ key : OrdinaryProposalKey,
      ordinaryFields x (ω.2 key) = shiftedOrdinaryFields x ω.1 key.2.2)
    {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {C c₁ : ℝ≥0} (hc : c₁ < C)
    (hE : S17.Splicing (x.passage ξ.val 0)) (hpos : (x.passage ξ.val 0).PositiveUnits)
    (hreg : ∀ᵐ ω ∂x.law, P570.Regular x ξ D C ω)
    {r : CapShape} (hr : r.Geometry) {a A e B a' dm : ℝ} (ha : 0 < a) (he : 0 < e)
    (he2 : e < ((C:ℝ) - c₁) * a / (16 * C))
    {M : ℕ} {z : Fin M → ℂ} {s : ℝ} (hs : 0 < s) (hz : ∀ j, Metric.closedBall (z j) (8 * s) ⊆ ring) {m : ℕ} {H : Finset ℚ}
    {L : Layout} {comp : Fin (L.count+1) → Fin M} {bin : Fin (L.count+1) → Fin r.bins}
    (hslot : ∀ α, L.slot α = comp α) (hregion : ∀ α, L.region α = (fun w => z (comp α) + s * w) '' r.V (bin α))
    {Reg : Set (S15.LocalPair shellWindow)} {M₀ : ℝ}
    (hW : Works x ξ D r a A e z s m B a' dm H L comp bin Reg M₀) {c : S15.GridCode} (h : Safe c)
    {E : Fin M → Fin r.bins → Set (OrdinaryFieldSample Ω)} (hEm : ∀ j k, MeasurableSet (E j k))
    (hEs : ∀ j k, ∀ ω ∈ E j k, PlacedShortcut x ξ D c₁ r a A e (sub (actualShell c) (z j) s m) k ω)
    {ref : Measure (OrdinaryProposalSample Ω)} (hac : ordinaryProposalLaw x ≪ ref ∧ ref ≪ ordinaryProposalLaw x)
    {T : Fin (L.count+1) → Kernel (OrdinaryProposalSample Ω) (OrdinaryProposalSample Ω)} {Λ : ℝ≥0}
    {S : Set (OrdinaryProposalSample Ω)} (hSm : MeasurableSet S)
    (hS : ∀ ω ∈ S, zoom c (ordinaryFields x ω.1) ∈ Reg ∧ ∃ j : Fin M, ∃ b ∈ H, ω.2 (c, j, b) ∈ ⋃ k, E j k)
    (hle : ∀ α, (ref.restrict S).bind (T α) ≤ (Λ : ℝ≥0∞) • ref)
    (hout : ∀ α, ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ᵐ ω' ∂T α ω,
      ordinaryFields x ω'.1 = S16.changedFields ((L.recipe α).placed (actualShell c)) (ordinaryFields x ω.1) ∧
      supportedPair x ξ (actualShell c) ω'.1 = supportedPair x ξ (actualShell c) ω.1 ∧
      profilesIn x ξ (place (actualShell c) '' L.region α) ω'.1 =
        profilesIn x ξ (place (actualShell c) '' L.region α) (ω.2 (c, L.slot α, L.height α)))
    {V : Set Chart} {p₀ p₁ : Chart} (hV : IsOpen V) (hdisk : disk c ⊆ V) (hp₀ : p₀ ∉ disk c) (hp₁ : p₁ ∉ disk c)
    {y : ShellSystem Ω} (y1 : y.offset = m) (y2 : y.saving = ((C:ℝ) - c₁) * a / 2) (y3 : y.chamber = B) (y4 : 0 ≤ y.error)
    (y5 : y.length = a') :
    ∃ choice : OrdinaryProposalSample Ω → Fin (L.count+1), Measurable choice ∧ ∀ᵐ ω ∂ordinaryProposalLaw x, ω ∈ S →
      Visits (x.metric ξ D ω.1.1) c V p₀ p₁ → ∀ᵐ ω' ∂T (choice ω) ω, ShellGain x ξ D y C c V p₀ p₁ ω' := by
  have hf := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  obtain ⟨pick, hpm, hpick⟩ := (hW c h).2.2 V p₀ p₁ hV hdisk hp₀ hp₁
  have hM : Nonempty (Fin M) := ⟨comp 0⟩
  have hbins : Nonempty (Fin r.bins) := ⟨bin 0⟩
  obtain ⟨sel, hsm, hsel⟩ := exists_pick (X := OrdinaryProposalSample Ω) (ι := Fin M × ℚ × Fin r.bins)
    (Finset.univ ×ˢ (H ×ˢ Finset.univ)) (A := fun i => {ω | ω.2 (c, (i.1 : ℕ), i.2.1) ∈ E i.1 i.2.2})
    (fun i => ((measurable_pi_apply _).comp measurable_snd) (hEm i.1 i.2.2))
  let choice : OrdinaryProposalSample Ω → Fin (L.count+1) := fun ω =>
    pick (ordinaryFields x ω.1) (sel ω).1 (sel ω).2.1 (sel ω).2.2
  have hcm : Measurable choice := by
    have h1 : Measurable fun v : (Fin M × ℚ × Fin r.bins) × FieldPair => pick v.2 v.1.1 v.1.2.1 v.1.2.2 :=
      measurable_from_prod_countable_right fun i => hpm i.1 i.2.1 i.2.2
    exact h1.comp (hsm.prodMk (hf.comp measurable_fst))
  refine ⟨choice, hcm, ?_⟩
  have good : ∀ᵐ ω ∂x.law, x.NormalizedComparison 0 ω ∧ P569.Settled x ξ.val ω ∧ P570.Regular x ξ D C ω := by
    filter_upwards [hx.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2 ξ.val, hreg] with ω h1 h2 h3
    exact ⟨(h1 0).2.2, h2 0, h3⟩
  have good' : ∀ᵐ ω ∂ordinaryProposalLaw x, ω ∈ S → ∀ α, ∀ᵐ ω' ∂T α ω,
      x.NormalizedComparison 0 ω'.1.1 ∧ P569.Settled x ξ.val ω'.1.1 ∧ P570.Regular x ξ D C ω'.1.1 := by
    refine (ae_restrict_iff' hSm).1 (ae_all_iff.2 fun α => ?_)
    exact (hac.1.restrict _).ae_le (P570.ae_of_bind_le (hle α) (hac.2.ae_le (P570.sample_ae hx good)))
  filter_upwards [hpool, lift_ae hx hpick, good', ae_all_iff.2 hout] with ω w1 w2 w3 w4 hωS hvis
  have hvis' : Visits (P569.fieldMetric ξ D (ordinaryFields x ω.1).1) c V p₀ p₁ := hvis
  obtain ⟨hzR, j₀, b₀, hb₀, hj₀⟩ := hS ω hωS
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hj₀
  obtain ⟨g1, g2⟩ := hsel ω ⟨(j₀, b₀, k₀), by simp [hb₀], hk₀⟩
  have hbH : (sel ω).2.1 ∈ H := (Finset.mem_product.1 (Finset.mem_product.1 g1).2).1
  obtain ⟨p', q', hfit, K, t, hK, hcert, ht⟩ := hEs _ _ _ g2
  have hfield : x.field (ω.2 (c, ((sel ω).1 : ℕ), (sel ω).2.1)).1 = shift (ordinaryFields x ω.1).1 (sel ω).2.1 :=
    congrArg Prod.fst (w1 (c, ((sel ω).1 : ℕ), (sel ω).2.1))
  rw [hfield] at hfit ht
  obtain ⟨e1, e2, e3, hcross⟩ := w2 hzR hvis' (sel ω).1 (sel ω).2.1 hbH (sel ω).2.2 p' q' hfit
  filter_upwards [w3 hωS (choice ω), w4 (choice ω)] with ω' v1 v2
  obtain ⟨v2, -, v3⟩ := v2
  have hF : x.field ω'.1.1 = (ordinaryFields x ω.1).1 + regular ⊤ ((L.recipe (choice ω)).placed (actualShell c)) :=
    congrArg Prod.fst v2
  have e1' : comp (choice ω) = (sel ω).1 := e1
  have e2' : L.height (choice ω) = (sel ω).2.1 := e2
  have e3' : bin (choice ω) = (sel ω).2.2 := e3
  rw [hregion, hslot, e1', e2', e3', place_sub (actualShell c) _ _ m] at v3
  refine gain_at hx hE hpos hc hr ha he he2 hs (hz (sel ω).1) (y := y) y1 y2 y3 y4 y5 v1.1 v1.2.1 v1.2.2 v3
    hfit.2.2.1 hK hcert ht ?_
  change Crosses (P569.fieldMetric ξ D (x.field ω'.1.1)) _ _ _ _ _ _ _ _ _ _ _
  rw [hF]
  exact hcross

end CriticalFK.P567
