import CriticalFK.P941Along
import CriticalFK.P616Final

/-! P941, part 11: **the limit**. If two tests have equal integrals over the cuts of all disks, they have equal integrals over the cuts of the sphere: Fatou's
lemma for `T₁ + (cap - T₂)`, and the same with exchanged tests. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49 P616
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

variable {N : Rim → ℝ≥0∞} {a b : ℝ} {m : ℕ} {Φ : Probe}

/-- The sum over the loops of one surface of the means over the roots. -/
def Sums {W : Window} (ρ : Sph) (Ψ : Rim × Core → ℝ≥0∞) (x : Fld W × LoopCollection) (s : ℝ≥0∞) : Prop :=
  ∃ v : Loop → ℝ≥0∞, (∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) → Val ρ Ψ (x, occurrenceLoop i) (v (occurrenceLoop i))) ∧ s = around0 x.2 v

theorem tst_meas (hr : Measurable rimArea) (hN : Measurable N) {Θ : Core → ℝ≥0∞} (hΘ : Measurable Θ) : Measurable (tst (wt N a b m) Φ Θ) :=
  (((wt_meas hr hN a b m).comp measurable_fst).mul ((val_meas Φ).comp measurable_fst)).mul (hΘ.comp measurable_snd)

theorem gauge_le (I : Core) : gauge I.1 ≤ 1 := ENNReal.inv_le_one.2 le_self_add

/-- The generic levels `a`. -/
def Generic (a : ℝ) : Prop := ∀ᵐ y ∂ballLaw, mass 2 y.1 ≠ ENNReal.ofReal a ∧ ∀ L ∈ Lp deletedPlane y.2, ar y.1 L ≠ ENNReal.ofReal a

theorem cut_sums {W : Window} {ρ : Sph} (hW : Kind W ρ) {M : Measure (Fld W)} {ν : Measure LoopCollection} [SigmaFinite M] [IsProbabilityMeasure ν]
    {J : Measure (Rec W)} (H : CutLaw W ρ M ν around J) (hr : Measurable rimArea) (hN : Measurable N) {Θ : Core → ℝ≥0∞} (hΘ : Measurable Θ)
    (h1 : ∀ I, Θ I ≤ gauge I.1) : ∃ T : Fld W × LoopCollection → ℝ≥0∞, Measurable T ∧
      ∫⁻ r, wt N a b m r.rim * Φ.val r.rim * Θ r.core ∂J = ∫⁻ x, T x ∂M.prod ν ∧ ∀ᵐ x ∂M.prod ν, Sums ρ (tst (wt N a b m) Φ Θ) x (T x) :=
  cut_integral hW H (tst_meas hr hN hΘ) fun q => ((tst_le (wt_le N a b m) q).trans (h1 _)).trans (gauge_le _)

theorem limit_le (hC : Coupling) (hR : RimLimit) (hr : Measurable rimArea) (hN : Measurable N) (hN' : Reads a N) (hH : Holes)
    (hU : ∀ᵐ y ∂ballLaw, Unbounded y.2 ∧ y.2.IsSimpleDisjoint) (hE : E1_twoEnded) (hp : E1_polar) (hd : E2_deep) (hc : E2_count) (ha : 0 < a) (hb : 0 ≤ b)
    (ga : Generic a) (gb : Generic b) {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) {Θ₁ Θ₂ : Core → ℝ≥0∞} (m1 : Measurable Θ₁) (m2 : Measurable Θ₂)
    (h1 : ∀ I, Θ₁ I ≤ gauge I.1) (h2 : ∀ I, Θ₂ I ≤ gauge I.1)
    (he : ∀ l : ℝ, 0 < l → ∃ J', DiskCut l around J' ∧
      ∫⁻ r, wt N a b m r.rim * Φ.val r.rim * Θ₁ r.core ∂J' = ∫⁻ r, wt N a b m r.rim * Φ.val r.rim * Θ₂ r.core ∂J') :
    ∫⁻ r, wt N a b m r.rim * Φ.val r.rim * Θ₁ r.core ∂J ≤ ∫⁻ r, wt N a b m r.rim * Φ.val r.rim * Θ₂ r.core ∂J := by
  have kd : Kind pWin (pt 1) := Or.inl ⟨rfl, rfl⟩
  have kp : Kind deletedPlane pole := Or.inr ⟨rfl, rfl⟩
  have := plane_sigma hE
  have hB : SFinite ballLaw := inferInstanceAs (SFinite (twoEnded.prod S49.whole))
  obtain ⟨l, K, κ, S, hκ, hl, hl0, hK, mS, hlaw, hae, hlast⟩ := hC
  have hds := fun j => disk_sigma (hl j)
  obtain ⟨T₁, mT₁, e₁, s₁⟩ := cut_sums (a := a) (b := b) (m := m) (Φ := Φ) kp hJ hr hN m1 h1
  obtain ⟨T₂, mT₂, e₂, s₂⟩ := cut_sums (a := a) (b := b) (m := m) (Φ := Φ) kp hJ hr hN m2 h2
  choose J' hJ' he' using fun j => he (l j) (hl j)
  choose U₁ mU₁ d₁ t₁ using fun j => cut_sums (a := a) (b := b) (m := m) (Φ := Φ) kd (hJ' j) hr hN m1 h1
  choose U₂ mU₂ d₂ t₂ using fun j => cut_sums (a := a) (b := b) (m := m) (Φ := Φ) kd (hJ' j) hr hN m2 h2
  let D : ℝ≥0∞ → ℝ≥0∞ := cap a b
  have mD : Measurable D := cap_meas a b
  have mDx : Measurable fun x : Core => D (mass 2 x.1) := mD.comp (P601.measurable_mass.comp measurable_fst)
  have mDy : Measurable fun y : Ball => D (mass 2 y.1) := mD.comp (P602.measurable_mass.comp measurable_fst)
  have hfin : ∫⁻ y : Ball, D (mass 2 y.1) ∂ballLaw < ⊤ := cap_fin hE ha hb
  let P := ballLaw ⊗ₘ κ
  have hfst : P.map Prod.fst = ballLaw := Measure.fst_compProd _ _
  have up : ∀ {Q : Ball → Prop}, (∀ᵐ y ∂ballLaw, Q y) → ∀ᵐ ω ∂P, Q ω.1 := fun {Q} h =>
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact h)
  let g : ℕ → Core → ℝ≥0∞ := fun j x => U₁ j x + (D (mass 2 x.1) - U₂ j x)
  have mg : ∀ j, Measurable (g j) := fun j => (mU₁ j).add (mDx.sub (mU₂ j))
  let f : ℕ → Ball × (ℕ → Core) → ℝ≥0∞ := fun j => (S j).indicator fun ω => g j (ω.2 j)
  have mev : ∀ j, Measurable fun ω : Ball × (ℕ → Core) => ω.2 j := fun j => (measurable_pi_apply j).comp measurable_snd
  have mf : ∀ j, Measurable (f j) := fun j => ((mg j).comp (mev j)).indicator (mS j)
  let F : Ball → ℝ≥0∞ := fun y => T₁ y + (D (mass 2 y.1) - T₂ y)
  have mF : Measurable F := mT₁.add (mDy.sub mT₂)
  have hs := sample_ae hE hp hd hc hU hl hK mS hlaw hae
  -- convergence
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j => f j ω) atTop (𝓝 (F ω.1)) := by
    have k1 := ae_all_iff.2 fun j => on_event mS hlaw j (t₁ j)
    have k2 := ae_all_iff.2 fun j => on_event mS hlaw j (t₂ j)
    filter_upwards [hs, hae, up s₁, up s₂, up ga, up gb, up hH, k1, k2] with ω ⟨Y, c, hT⟩ h ⟨v₁, hv₁, q₁⟩ ⟨v₂, hv₂, q₂⟩ na nb hh p₁ p₂
    have T : ∀ᶠ j in atTop, Track ω.1 (K j) (c j) (ω.2 j) := h.2.1.mono hT
    have conv : ∀ {Θ : Core → ℝ≥0∞} {t : ℝ≥0∞} {u : ℕ → ℝ≥0∞} {v : Loop → ℝ≥0∞}, (∀ I, Θ I ≤ gauge I.1) →
        (∀ i : Occurrence ω.1.2, S08.surroundsZero (occurrenceLoop i) →
          Val (W := deletedPlane) pole (tst (wt N a b m) Φ Θ) (ω.1, occurrenceLoop i) (v (occurrenceLoop i))) → t = around0 ω.1.2 v →
        (∀ j, ω ∈ S j → Sums (pt 1) (tst (wt N a b m) Φ Θ) (ω.2 j) (u j)) → Tendsto u atTop (𝓝 t) := by
      intro Θ t u v hΘ hv ht hu
      have : ∀ j, ∃ v' : Loop → ℝ≥0∞, ω ∈ S j → (∀ i : Occurrence (ω.2 j).2, S08.surroundsZero (occurrenceLoop i) →
          Val (W := pWin) (pt 1) (tst (wt N a b m) Φ Θ) (ω.2 j, occurrenceLoop i) (v' (occurrenceLoop i))) ∧ u j = around0 (ω.2 j).2 v' := fun j => by
        by_cases hj : ω ∈ S j
        · obtain ⟨v', h'⟩ := hu j hj; exact ⟨v', fun _ => h'⟩
        · exact ⟨0, fun h => (hj h).elim⟩
      choose v' hv' using this
      rw [ht]
      refine (sum_tendsto hR hN' ha Y hK T h.2.2 hh na.1 na.2 nb.2 (fun I => (hΘ I).trans (gauge_le I)) hv
        (h.2.1.mono fun j hj => (hv' j hj).1)).congr' ?_
      filter_upwards [h.2.1] with j hj
      exact (hv' j hj).2.symm
    have c₁ := conv h1 hv₁ q₁ p₁
    have c₂ := conv h2 hv₂ q₂ p₂
    have c₃ : Tendsto (fun j => D (mass 2 (ω.2 j).1)) atTop (𝓝 (D (mass 2 ω.1.1))) := cap_tendsto h.2.2 na.1
    refine (c₁.add (ENNReal.Tendsto.sub c₃ c₂ (Or.inl ((cap_le a b _).trans_lt ENNReal.one_lt_top).ne))).congr' ?_
    filter_upwards [h.2.1] with j hj
    exact (indicator_of_mem hj (fun ω : Ball × (ℕ → Core) => g j (ω.2 j))).symm
  -- the bounds
  have b₂ : ∀ᵐ y ∂ballLaw, T₂ y ≤ D (mass 2 y.1) := by
    have hs' := fine_ae ⟨l, K, κ, S, hκ, hl, hl0, hK, mS, hlaw, hae, hlast⟩ hE hp hd hc hU
    filter_upwards [s₂, hs'] with y ⟨v, hv, q⟩ Y
    rw [q]
    exact sum_le kp hN' Y.simple hv h2 Y.null
  have b' : ∀ j, ∀ᵐ x ∂coreLaw (l j), U₂ j x ≤ D (mass 2 x.1) := fun j => by
    filter_upwards [t₂ j, fineDisk_ae hp hc (hl j)] with x ⟨v, hv, q⟩ X
    rw [q]
    exact sum_le kd hN' X.simple hv h2 X.null
  -- the integrals over the disks
  have hj : ∀ j, ∫⁻ ω, f j ω ∂P ≤ ∫⁻ y : Ball, D (mass 2 y.1) ∂ballLaw := fun j => by
    calc ∫⁻ ω, f j ω ∂P = ∫⁻ x, g j x ∂(P.restrict (S j)).map fun ω => ω.2 j := by
          rw [lintegral_indicator (mS j), lintegral_map (mg j) (mev j)]
      _ ≤ ∫⁻ x, g j x ∂(ENNReal.ofReal (l j ^ (-2 : ℝ)) • coreLaw (l j)) := lintegral_mono' (hlaw j) le_rfl
      _ = ENNReal.ofReal (l j ^ (-2 : ℝ)) * ∫⁻ x, D (mass 2 x.1) ∂coreLaw (l j) := by
          rw [lintegral_smul_measure, smul_eq_mul]
          congr 1
          have e3 : ∫⁻ x, U₁ j x ∂coreLaw (l j) = ∫⁻ x, U₂ j x ∂coreLaw (l j) := (d₁ j).symm.trans ((he' j).trans (d₂ j))
          rw [lintegral_add_left (mU₁ j), e3, ← lintegral_add_left (mU₂ j)]
          exact lintegral_congr_ae ((b' j).mono fun x hx => add_tsub_cancel_of_le hx)
      _ ≤ _ := scaled_le hE (hl j) mD
  have key : ∫⁻ y, F y ∂ballLaw ≤ ∫⁻ y : Ball, D (mass 2 y.1) ∂ballLaw := by
    calc ∫⁻ y, F y ∂ballLaw = ∫⁻ ω, F ω.1 ∂P := by rw [← hfst, lintegral_map mF measurable_fst]
      _ = ∫⁻ ω, liminf (fun j => f j ω) atTop ∂P := lintegral_congr_ae (hlim.mono fun ω h => h.liminf_eq.symm)
      _ ≤ liminf (fun j => ∫⁻ ω, f j ω ∂P) atTop := lintegral_liminf_le mf
      _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall hj).frequently
  have hsub : ∫⁻ y, (D (mass 2 y.1) - T₂ y) ∂ballLaw ≠ ⊤ := ((lintegral_mono fun y => tsub_le_self).trans_lt hfin).ne
  have e4 : ∫⁻ y : Ball, D (mass 2 y.1) ∂ballLaw = ∫⁻ y, T₂ y ∂ballLaw + ∫⁻ y, (D (mass 2 y.1) - T₂ y) ∂ballLaw := by
    rw [← lintegral_add_left mT₂]
    exact lintegral_congr_ae (b₂.mono fun y hy => (add_tsub_cancel_of_le hy).symm)
  rw [e4, lintegral_add_left mT₁] at key
  rw [e₁, e₂]
  exact (ENNReal.add_le_add_iff_right hsub).1 key

end CriticalFK.P941
