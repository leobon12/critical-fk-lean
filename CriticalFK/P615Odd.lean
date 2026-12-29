import CriticalFK.P615Even

/-! P615, one round, odd levels: the first loop is the first loop of the disk around the mark. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

local instance : PolishSpace LoopCollection := collection_polish
local instance : PolishSpace Loop := loop_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

variable {R : Reader}

theorem Hole.norm_lt {n : ℕ} {y : Core} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) : ‖z‖ < 1 := by
  obtain ⟨w, hw, he⟩ := H.2.2.sub H.mem
  rw [points_ringWin] at hw
  rw [← OnePoint.coe_injective he]; exact hw.2

/-- The marks for which everything is known at an odd level. -/
structure OddGood (R : Reader) (C : CutReader 0) (E : Set MDuo) (k : MDuo × ℂ → ℂ) (s : Side) (σ : List ℕ) (p : MDuo) : Prop where
  mem : p ∈ E
  at_ : p ∈ At s σ
  vw : view R p ∈ C.good
  ct : view R (content s σ p) ∈ C.good
  ch : ∀ u, ‖u‖ < 1 → k (p, u) = incl s σ p u

/-- The hypothesis of an odd level at one address. -/
def OddAt (R : Reader) (E : Set MDuo) (s : Side) (σ : List ℕ) : Prop := ∀ p ∈ E, p ∈ At s σ →
  (∀ L z O I, Hole 0 (view R (content s σ p)) L z O I →
    ∃ L₁ O₁, Hole 0 (view R p) L₁ (incl s σ p z) O₁ I ∧ rimArea O ≤ rimArea O₁ ∧
      ∀ t z₁, AtLabel L z I t z₁ → AtLabel L₁ (incl s σ p z) I t (incl s σ p z₁)) ∧
  ∀ p' ∈ E, p' ∈ At s σ → dat s σ p.1 = dat s σ p'.1 → ∀ L L' z z' O I I' L₁ L₁' O₁ O₁' I₁ I₁',
    Hole 0 (view R (content s σ p)) L z O I → Hole 0 (view R (content s σ p')) L' z' O I' →
    Hole 0 (view R p) L₁ (incl s σ p z) O₁ I₁ → Hole 0 (view R p') L₁' (incl s σ p' z') O₁' I₁' → O₁ = O₁'

variable {C : CutReader 0} {E : Set MDuo} {k : MDuo × ℂ → ℂ} {s : Side} {σ : List ℕ}

/-- A cut in the disk and the same cut in the whole surface. -/
theorem OddGood.lift (hE : OddAt R E s σ) {p : MDuo} (hp : OddGood R C E k s σ p) {z : ℂ} (hz : z ∈ flat (C.loop (view R (content s σ p))).trace) :
    incl s σ p z ∈ flat (C.loop (view R p)).trace ∧
      (C.cut (view R p, incl s σ p z)).2 = (C.cut (view R (content s σ p), z)).2 ∧
      rimArea (C.cut (view R (content s σ p), z)).1 ≤ rimArea (C.cut (view R p, incl s σ p z)).1 ∧
      ∀ t z₁, AtLabel (C.loop (view R (content s σ p))) z (C.cut (view R (content s σ p), z)).2 t z₁ →
        AtLabel (C.loop (view R p)) (incl s σ p z) (C.cut (view R p, incl s σ p z)).2 t (incl s σ p z₁) := by
  obtain ⟨L₁, O₁, hL, ha, hl⟩ := (hE p hp.mem hp.at_).1 _ _ _ _ (C.hole _ hp.ct z hz)
  obtain ⟨h1, h2, h3⟩ := CutReader.read hp.vw hL
  rw [h3, ← h1]
  exact ⟨h1 ▸ h2, rfl, ha, hl⟩

theorem OddGood.same (hE : OddAt R E s σ) {p p' : MDuo} (hp : OddGood R C E k s σ p) (hp' : OddGood R C E k s σ p') (hd : dat s σ p.1 = dat s σ p'.1)
    {z z' : ℂ} (hz : z ∈ flat (C.loop (view R (content s σ p))).trace) (hz' : z' ∈ flat (C.loop (view R (content s σ p'))).trace)
    (hO : (C.cut (view R (content s σ p), z)).1 = (C.cut (view R (content s σ p'), z')).1) :
    (C.cut (view R p, incl s σ p z)).1 = (C.cut (view R p', incl s σ p' z')).1 := by
  have H1 := C.hole _ hp.ct _ hz
  have H2 := C.hole _ hp'.ct _ hz'
  rw [← hO] at H2
  exact (hE p hp.mem hp.at_).2 p' hp'.mem hp'.at_ hd _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 (C.hole _ hp.vw _ (hp.lift hE hz).1) (C.hole _ hp'.vw _ (hp'.lift hE hz').1)

theorem OddGood.pos (hE : OddAt R E s σ) {p : MDuo} (hp : OddGood R C E k s σ p) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    C.at' (view R p) (incl s σ p (C.base (view R (content s σ p)))) t =
      C.cut (view R p, incl s σ p (C.pos (view R (content s σ p), C.base (view R (content s σ p)), t))) := by
  have hb := C.mbas _ hp.ct
  have l0 := hp.lift hE hb
  exact congrArg (fun z => C.cut (view R p, z)) (CutReader.label_pos hp.vw l0.1 ht (l0.2.2.2 t _ (CutReader.pos_label hp.ct hb ht))).symm

/-- **The cut of an odd level**: the inside is the one of the first loop of the disk, the outside a function of `dat` and of the outside in the disk. -/
theorem odd_reader (H : RoundLaw R) (hE : OddStep R) (C : CutReader 0) {s : Side} {σ : List ℕ} (he : ¬ Even σ.length) :
    ∃ h : Dat × Rim → Rim, Measurable h ∧ ∀ᵐ p ∂markedLaw.restrict (At s σ), (view R p ∈ C.good ∧
        incl s σ p (C.base (view R (content s σ p))) ∈ flat (C.loop (view R p)).trace) ∧
      ∀ᵐ t ∂rootLaw, ∀ q, q = C.at' (view R (content s σ p)) (C.base (view R (content s σ p))) t → rimArea q.1 ≤ rimArea (h (dat s σ p.1, q.1)) ∧
        C.at' (view R p) (incl s σ p (C.base (view R (content s σ p)))) t = (h (dat s σ p.1, q.1), q.2) := by
  have := H.sfin
  have := dat_rim_sep
  have hσ : σ ≠ [] := by rintro rfl; exact he (by simp)
  obtain ⟨E, hE1, hE2⟩ := hE
  have hE : OddAt R E s σ := hE2 s σ he
  obtain ⟨mAt, mdat, mcore, k, mk, hk⟩ := H.mcell s σ hσ
  have hgood : ∀ᵐ p ∂markedLaw.restrict (At s σ), OddGood R C E k s σ p := by
    filter_upwards [ae_restrict_of_ae hE1, ae_restrict_mem₀ mAt, ae_restrict_of_ae (H.view_ae C.full), H.cell_ae C.full hσ, hk] with p h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, fun u hu => h5 u (Or.inl hu)⟩
  have mc1 : AEMeasurable (fun q : MDuo × ℝ => view R (content s σ q.1)) ((markedLaw.restrict (At s σ)).prod rootLaw) :=
    mcore.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have mfst : AEMeasurable (fun q : MDuo × ℝ => view R q.1) ((markedLaw.restrict (At s σ)).prod rootLaw) :=
    (H.mview.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have mp : AEMeasurable (fun q : MDuo × ℝ => C.pos (view R (content s σ q.1), C.base (view R (content s σ q.1)), q.2)) ((markedLaw.restrict (At s σ)).prod rootLaw) :=
    C.mpos.comp_aemeasurable (mc1.prodMk ((C.mbase.comp_aemeasurable mc1).prodMk measurable_snd.aemeasurable))
  have mg : AEMeasurable (fun q : MDuo × ℝ => (C.cut (view R q.1, k (q.1, C.pos (view R (content s σ q.1), C.base (view R (content s σ q.1)), q.2)))).1)
      ((markedLaw.restrict (At s σ)).prod rootLaw) :=
    measurable_fst.comp_aemeasurable (C.mcut.comp_aemeasurable (mfst.prodMk (mk.comp_aemeasurable (measurable_fst.aemeasurable.prodMk mp))))
  have mr : AEMeasurable (fun q : MDuo × ℝ => (C.at' (view R (content s σ q.1)) (C.base (view R (content s σ q.1))) q.2).1) ((markedLaw.restrict (At s σ)).prod rootLaw) :=
    measurable_fst.comp_aemeasurable (C.measurable_base_at.comp_aemeasurable (mc1.prodMk measurable_snd.aemeasurable))
  have mf : AEMeasurable (fun q : MDuo × ℝ => (dat s σ q.1.1, (C.at' (view R (content s σ q.1)) (C.base (view R (content s σ q.1))) q.2).1))
      ((markedLaw.restrict (At s σ)).prod rootLaw) := (mdat.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk mr
  have hae : ∀ᵐ q ∂(markedLaw.restrict (At s σ)).prod rootLaw, q ∈ {q : MDuo × ℝ | OddGood R C E k s σ q.1 ∧ q.2 ∈ Ico (0 : ℝ) 1} :=
    (Measure.quasiMeasurePreserving_fst.ae hgood).and (Measure.quasiMeasurePreserving_snd.ae root_ae)
  have hr : ∀ {p t}, OddGood R C E k s σ p → t ∈ Ico (0 : ℝ) 1 →
      C.pos (view R (content s σ p), C.base (view R (content s σ p)), t) ∈ flat (C.loop (view R (content s σ p))).trace := fun hp ht =>
    CutReader.pos_mem hp.ct (C.mbas _ hp.ct) ht
  have hki : ∀ {p t}, OddGood R C E k s σ p → t ∈ Ico (0 : ℝ) 1 → k (p, C.pos (view R (content s σ p), C.base (view R (content s σ p)), t)) =
      incl s σ p (C.pos (view R (content s σ p), C.base (view R (content s σ p)), t)) := fun hp ht => hp.ch _ (C.hole _ hp.ct _ (hr hp ht)).norm_lt
  obtain ⟨h, mh, hh⟩ := factor mf mg hae (by
    rintro ⟨p, t⟩ ⟨hp, ht⟩ ⟨p', t'⟩ ⟨hp', ht'⟩ heq
    obtain ⟨hd, hO⟩ := Prod.ext_iff.1 heq
    show (C.cut (view R p, k (p, _))).1 = (C.cut (view R p', k (p', _))).1
    rw [hki hp ht, hki hp' ht']
    exact hp.same hE hp' hd (hr hp ht) (hr hp' ht') hO)
  refine ⟨h, mh, ?_⟩
  filter_upwards [hgood, Measure.ae_ae_of_ae_prod hh] with p hp hpt
  refine ⟨⟨hp.vw, (hp.lift hE (C.mbas _ hp.ct)).1⟩, ?_⟩
  filter_upwards [hpt, root_ae] with t h1 h2
  rintro q rfl
  have l1 := hp.lift hE (hr hp h2)
  have h3 : (C.cut (view R p, k (p, C.pos (view R (content s σ p), C.base (view R (content s σ p)), t)))).1 =
    h (dat s σ p.1, (C.at' (view R (content s σ p)) (C.base (view R (content s σ p))) t).1) := h1
  rw [hki hp h2] at h3
  rw [← h3, hp.pos hE h2]
  exact ⟨l1.2.2.1, Prod.ext rfl l1.2.1⟩

theorem odd_form (H : RoundLaw R) (hE : OddStep R) (C : CutReader 0) (he : ¬ Even σ.length) :
    ∃ h : Dat × Rim → Rim, Measurable h ∧ ∀ (Φ : ℝ × Rim → ℝ≥0∞) (G : ℝ × Core → ℝ≥0∞), Measurable Φ → Measurable G →
      ∫⁻ p in At s σ, rootMean C Φ G (tot p.1.1) (view R p) (C.base (view R p)) ∂markedLaw =
        ∫⁻ x, (S44.cell s x σ).elim 0 (fun v => C.cutInt (tot v.duo.1) fun q =>
          (if rimArea q.1 ≤ rimArea (h (dat s σ x, q.1)) then Φ (tot x.1, h (dat s σ x, q.1)) else 0) * G (tot x.1, q.2)) ∂S44.duoLaw := by
  have hσ : σ ≠ [] := by rintro rfl; exact he (by simp)
  obtain ⟨h, mh, hh⟩ := odd_reader H hE C (s := s) he
  refine ⟨h, mh, fun Φ G mΦ mG => ?_⟩
  let Θ : Dat × Rim × Core → ℝ≥0∞ := fun q => (if rimArea q.2.1 ≤ rimArea (h (q.1, q.2.1)) then Φ (q.1.1, h (q.1, q.2.1)) else 0) * G (q.1.1, q.2.2)
  have mh1 : Measurable fun q : Dat × Rim × Core => h (q.1, q.2.1) := mh.comp (measurable_fst.prodMk measurable_snd.fst)
  have mΘ : Measurable Θ :=
    (Measurable.ite (measurableSet_le (measurable_rimArea.comp measurable_snd.fst) (measurable_rimArea.comp mh1))
      (mΦ.comp (measurable_fst.fst.prodMk mh1)) measurable_const).mul (mG.comp (measurable_fst.fst.prodMk measurable_snd.snd))
  let Ψ : Dat × Core → ℝ≥0∞ := fun q => ∫⁻ t, Θ (q.1, C.at' q.2 (C.base q.2) t) ∂rootLaw
  have mΨ : Measurable Ψ :=
    (mΘ.comp (measurable_fst.fst.prodMk (C.measurable_base_at.comp (measurable_fst.snd.prodMk measurable_snd)))).lintegral_prod_right'
  have e1 : ∫⁻ p in At s σ, rootMean C Φ G (tot p.1.1) (view R p) (C.base (view R p)) ∂markedLaw =
      ∫⁻ p in At s σ, Ψ (dat s σ p.1, view R (content s σ p)) ∂markedLaw := by
    refine lintegral_congr_ae ?_
    filter_upwards [hh] with p hp
    have m : Measurable fun q : Rim × Core => Φ (tot p.1.1, q.1) * G (tot p.1.1, q.2) :=
      (mΦ.comp (measurable_const.prodMk measurable_fst)).mul (mG.comp (measurable_const.prodMk measurable_snd))
    refine (CutReader.root_int hp.1.1 (C.mbas _ hp.1.1) hp.1.2 m).trans (lintegral_congr_ae ?_)
    filter_upwards [hp.2] with t ht
    obtain ⟨h5, h6⟩ := ht _ rfl
    show Φ (tot p.1.1, (C.at' (view R p) _ t).1) * G (tot p.1.1, (C.at' (view R p) _ t).2) = (if _ then _ else _) * _
    rw [ite_eq_left h5, h6]; rfl
  rw [e1, H.cells s σ hσ Ψ mΨ]
  rfl

end CriticalFK.P615
