import CriticalFK.P567Assembly
import CriticalFK.H20Choice

/-! H20: the assembly (`P567.shells`) for caps at scale r.scale. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.H20
open I01 P567

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The assembly.** All constants are given; the interfaces supply the reference measure, the recipes and the shortcuts. -/
theorem shells [StandardBorelSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (hreal : OrdinaryProposalRealization_repaired)
    {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {C c₁ : ℝ≥0} (hc : c₁ < C)
    (hE : S17.Splicing (x.passage ξ.val 0)) (hpos : (x.passage ξ.val 0).PositiveUnits)
    (hreg : ∀ᵐ ω ∂x.law, P570.Regular x ξ D C ω)
    {r : CapShape} (hr : r.Geometry) {a A e p B a' dm q : ℝ} (ha : 0 < a) (he : 0 < e)
    (he2 : e < ((C:ℝ) - c₁) * a / (16 * C)) (hB : 0 < B) (ha' : 0 < a') (hdm : 0 < dm) (hq : 0 < q)
    {M : ℕ} {z : Fin M → ℂ} {s : ℝ} (hs : 0 < s) (hz : ∀ j, Metric.closedBall (z j) (8 * s) ⊆ ring) {m : ℕ} {H : Finset ℚ}
    (hamp : ∀ χ : S15.LocalPair nest → ℝ≥0∞, Measurable χ → (∀ v, χ v ≤ 1) →
      ENNReal.ofReal p ≤ ∫⁻ F, χ (S15.zoomPair nest 10 1 0 F.1 F.2) ∂fieldLaw x →
      ∫⁻ F, ∏ j, ∏ b ∈ H, (1 - χ (S15.zoomPair nest (10 + z j) s (m * Real.log 2) (shift F.1 (b:ℝ)) F.2)) ∂fieldLaw x ≤
        ENNReal.ofReal (q/2))
    (hlab : ∀ᶠ N : ℕ in atTop, ∃ G : Finset ℤ, S15.GoodLabels (1/4) N G ∧ ∀ i ∈ G, Able x ξ D c₁ r a A e p (i + m))
    {L : P567.Layout} (hL : L.Admissible) {comp : Fin (L.count+1) → Fin M} {bin : Fin (L.count+1) → Fin r.bins}
    (hslot : ∀ α, L.slot α = comp α) (hregion : ∀ α, L.region α = (fun w => z (comp α) + s * w) '' r.V (bin α))
    {Reg : Set (S15.LocalPair shellWindow)} (hRm : MeasurableSet Reg)
    (hR : fieldLaw x {F | S15.zoomPair shellWindow 10 1 0 F.1 F.2 ∉ Reg} ≤ ENNReal.ofReal (q/2)) {M₀ : ℝ}
    (hW : Works x ξ D r a A e z s m B a' dm H L comp bin Reg M₀) (hT : HasTransport x ξ.val L) :
    ∃ y : ShellSystem Ω, y.Valid x ξ D C ∧ y.Likely x (1/4) q := by
  obtain ⟨-, hfst, -, hpool⟩ := hreal Ω x hx
  obtain ⟨ref, T, hac, hMk, hdom, hout, hstab⟩ := hT
  obtain ⟨Λ, hΛ, hdom⟩ := hdom M₀
  have hf := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  -- events of the compartments
  choose χ hχm hχp hχ1 hχE using laws x ξ D c₁ r a A e p
  have hev : ∀ c j, ∃ E : Fin r.bins → Set (OrdinaryFieldSample Ω), (∀ k, MeasurableSet (E k)) ∧ (Safe c →
      (∀ᵐ F ∂fieldLaw x, ordinaryGivenFields x F (⋃ k, E k) = χ ((actualShell c).label + m)
        (S15.zoomPair nest (sub (actualShell c) (z j) s m).center (sub (actualShell c) (z j) s m).radius
          (((actualShell c).label + m : ℤ) * Real.log 2) F.1 F.2)) ∧
      ∀ k, ∀ ω ∈ E k, PlacedShortcut x ξ D c₁ r a A e (sub (actualShell c) (z j) s m) k ω) := by
    intro c j
    by_cases h : Safe c
    · obtain ⟨E, h1, h2⟩ := hχE ((actualShell c).label + m) (sub (actualShell c) (z j) s m)
        (mul_pos (P1450.radius_pos c) hs) rfl (sub_free h (hz j) m)
      exact ⟨E, h1, fun _ => h2⟩
    · exact ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun h' => absurd h' h⟩
  choose E hEm hEs using hev
  let U : S15.GridCode → Fin M → Set (OrdinaryFieldSample Ω) := fun c j => ⋃ k, E c j k
  have hUm : ∀ c j, MeasurableSet (U c j) := fun c j => MeasurableSet.iUnion (hEm c j)
  let y : ShellSystem Ω := ⟨m, B, 1, a', ((C:ℝ) - c₁) * a / 2, dm, Λ, L.count, L.recipe, ref, shellTest Reg M H U, T⟩
  have hview (c : S15.GridCode) : Measurable (shellView x c) := (hf.comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp measurable_snd)
  have hSm (c : S15.GridCode) : MeasurableSet (y.success x c) := hview c (shellTest_measurable hRm hUm c)
  have hsafe {c : S15.GridCode} (h : ¬ Safe c) : y.success x c = ∅ := by
    ext ω; simp only [mem_empty_iff_false, iff_false]; exact fun hω => h hω.1
  have hle (c : S15.GridCode) (α : Fin (L.count+1)) : (ref.restrict (y.success x c)).bind (T c α) ≤ (Λ : ℝ≥0∞) • ref := by
    by_cases h : Safe c
    · exact hdom c h α _ (hSm c) ((lift_ae hx (hW c h).1).mono fun ω hω hs => hω hs.2.1 α)
    · rw [hsafe h, Measure.restrict_empty, Measure.bind_zero_left]; exact Measure.zero_le _
  refine ⟨y, ⟨⟨hB, one_pos, ha', ?_, hdm, hΛ⟩, hac, fun α => (hL α).1, fun c => ⟨hSm c, fun α => ⟨hMk c α, hle c α, ?_⟩⟩,
    fun c => ?_, fun c V p₀ p₁ hV hdisk hp₀ hp₁ => ?_, ?_⟩, fun c => shellTest_measurable hRm hUm c,
    localLaw Reg z s m H χ, localLaw_measurable hRm hs hz m H hχm, fun c hc' => ?_, ?_⟩
  · have : (c₁:ℝ) < C := by exact_mod_cast hc
    have := sub_pos.2 this
    change 0 < ((C:ℝ) - c₁) * a / 2
    positivity
  · by_cases h : Safe c
    · exact ae_restrict_of_ae ((hout c h α).mono fun ω hω => hω.mono fun ω' h' => ⟨h'.1, h'.2.1⟩)
    · rw [hsafe h, Measure.restrict_empty]; exact ae_zero.symm ▸ Filter.eventually_bot
  · by_cases h : Safe c
    · refine (ae_restrict_iff' (hSm c)).2 ((lift_ae hx (hW c h).2.1).mono fun ω hω hs p q hp hq => ?_)
      exact hω hs.2.1 p q hp hq
    · rw [hsafe h, Measure.restrict_empty]; exact ae_zero.symm ▸ Filter.eventually_bot
  · by_cases h : Safe c
    · exact shell_effect hx hpool hc hE hpos hreg hr ha he he2 hs hz hslot hregion hW h (E := E c) (hEm c) (fun j => ((hEs c j) h).2)
        hac.2 (hSm c) (fun ω hω => ⟨hω.2.1, hω.2.2⟩) (hle c) (hout c h) hV hdisk hp₀ hp₁ (y := y) rfl rfl rfl zero_le_one rfl
    · exact ⟨fun _ => 0, measurable_const, Eventually.of_forall fun ω hω => by rw [hsafe h] at hω; exact absurd hω (notMem_empty ω)⟩
  · intro K hK b hb
    obtain ⟨G, h1, h2, h3⟩ := hstab K hK b hb
    exact ⟨G, h1, h2, fun N c h4 _ h5 α =>
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (h3 N c h4 h5 α)⟩
  · have h1 := chance_eq hx hs hz (y := y) (m := m) hUm (fun _ => rfl) hc' (fun j => ((hEs c j) hc').1)
    exact ae_of_ae_map hf.aemeasurable h1
  · refine hlab.mono fun N ⟨G, h1, h2⟩ => ⟨G, h1, fun i hi => ?_⟩
    exact failure_le hx hRm hs hz hχm hq.le hR (hamp _ (hχm _) (hχ1 _) (hχp _ (h2 i hi)))

end CriticalFK.H20
