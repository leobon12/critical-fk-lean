import CriticalFK.P615Transfer
import CriticalFK.P615Bound

/-! P615, one round, even levels: the disk around the mark is the inside of the first loop. -/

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

theorem dat_std : StandardBorelSpace Dat := by
  have : Countable Side := Finite.to_countable
  have h1 : StandardBorelSpace (Option S44.Duo) := Lib.N79_1Std.option_standard
  have h2 : StandardBorelSpace (Option (ℝ × Option S44.Duo)) := Lib.N79_1Std.option_standard
  have h3 : StandardBorelSpace (ℕ × Side × ℕ → Option (ℝ × Option S44.Duo)) := StandardBorelSpace.pi_countable
  exact StandardBorelSpace.prod
theorem sep_std (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] : MeasurableSpace.CountablySeparated X := by
  letI := upgradeStandardBorel X; infer_instance
theorem dat_sep : MeasurableSpace.CountablySeparated (Dat × ℝ) := by
  have := dat_std
  have : StandardBorelSpace (Dat × ℝ) := StandardBorelSpace.prod
  exact sep_std _
theorem dat_rim_sep : MeasurableSpace.CountablySeparated (Dat × Rim) := by
  have := dat_std
  have : StandardBorelSpace (Dat × Rim) := StandardBorelSpace.prod
  exact sep_std _

/-- The integral over a uniform root of the cut of the first loop, in one marked surface. -/
def rootMean (C : CutReader 0) (Φ : ℝ × Rim → ℝ≥0∞) (G : ℝ × Core → ℝ≥0∞) (l : ℝ) (y : Core) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ t, Φ (l, (C.at' y z t).1) * G (l, (C.at' y z t).2) ∂rootLaw

/-- The marks for which everything is known at an even level. -/
structure EvenGood (R : Reader) (C : CutReader 0) (E : Set MDuo) (ET : Set Core) (k : MDuo × ℂ → ℂ) (s : Side) (σ : List ℕ) (p : MDuo) : Prop where
  mem : p ∈ E
  at_ : p ∈ At s σ
  vw : view R p ∈ C.good
  ct : view R (content s σ p) ∈ ET
  ch : k (p, 1) = incl s σ p 1

/-- The hypothesis of an even level at one address. -/
def EvenAt (R : Reader) (E : Set MDuo) (s : Side) (σ : List ℕ) : Prop := ∀ p ∈ E, p ∈ At s σ →
  (∃ L O, Hole 0 (view R p) L (incl s σ p 1) O (view R (content s σ p))) ∧
  ∀ p' ∈ E, p' ∈ At s σ → dat s σ p.1 = dat s σ p'.1 → ∀ L O I L' O' I',
    Hole 0 (view R p) L (incl s σ p 1) O I → Hole 0 (view R p') L' (incl s σ p' 1) O' I' → O = O'

variable {C : CutReader 0} {E : Set MDuo} {ET : Set Core} {k : MDuo × ℂ → ℂ} {s : Side} {σ : List ℕ}

theorem EvenGood.start (hE : EvenAt R E s σ) {p : MDuo} (hp : EvenGood R C E ET k s σ p) :
    incl s σ p 1 ∈ flat (C.loop (view R p)).trace ∧ (C.cut (view R p, incl s σ p 1)).2 = view R (content s σ p) := by
  obtain ⟨L, O, hL⟩ := (hE p hp.mem hp.at_).1
  obtain ⟨-, h2, h3⟩ := CutReader.read hp.vw hL
  exact ⟨h2, by rw [h3]⟩

theorem EvenGood.hole (hE : EvenAt R E s σ) {p : MDuo} (hp : EvenGood R C E ET k s σ p) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Hole 0 (view R p) (C.loop (view R p)) (C.pos (view R p, incl s σ p 1, t)) (C.at' (view R p) (incl s σ p 1) t).1 (C.at' (view R p) (incl s σ p 1) t).2 :=
  CutReader.at_hole hp.vw (hp.start hE).1 ht

theorem EvenGood.same (hE : EvenAt R E s σ)
    (hT1 : ∀ n y y' L L' z z' O I I' t z₁ z₁' O₁ O₁' I₁ I₁', t ∈ Ico (0 : ℝ) 1 → Hole n y L z O I → Hole n y' L' z' O I' →
      AtLabel L z I t z₁ → AtLabel L' z' I' t z₁' → Hole n y L z₁ O₁ I₁ → Hole n y' L' z₁' O₁' I₁' → O₁ = O₁')
    {p p' : MDuo} (hp : EvenGood R C E ET k s σ p) (hp' : EvenGood R C E ET k s σ p') {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hd : dat s σ p.1 = dat s σ p'.1) :
    (C.at' (view R p) (incl s σ p 1) t).1 = (C.at' (view R p') (incl s σ p' 1) t).1 := by
  have s1 := hp.start hE
  have s2 := hp'.start hE
  have H1 := C.hole _ hp.vw _ s1.1
  have H2 := C.hole _ hp'.vw _ s2.1
  have eO := (hE p hp.mem hp.at_).2 p' hp'.mem hp'.at_ hd _ _ _ _ _ _ H1 H2
  rw [← eO] at H2
  exact hT1 0 _ _ _ _ _ _ _ _ _ t _ _ _ _ _ _ ht H1 H2 (CutReader.pos_label hp.vw s1.1 ht) (CutReader.pos_label hp'.vw s2.1 ht) (hp.hole hE ht) (hp'.hole hE ht)

theorem EvenGood.inner (hE : EvenAt R E s σ) {T : Core × ℝ → Core}
    (dT : ∀ I ∈ ET, ∀ n y L z O t z₁ O₁ I₁, t ∈ Ico (0 : ℝ) 1 → Hole n y L z O I → AtLabel L z I t z₁ → Hole n y L z₁ O₁ I₁ → I₁ = T (I, t))
    {p : MDuo} (hp : EvenGood R C E ET k s σ p) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : (C.at' (view R p) (incl s σ p 1) t).2 = T (view R (content s σ p), t) := by
  have s1 := hp.start hE
  have H1 := C.hole _ hp.vw _ s1.1
  rw [s1.2] at H1
  have hl := CutReader.pos_label hp.vw s1.1 ht
  rw [s1.2] at hl
  exact dT _ hp.ct 0 _ _ _ _ t _ _ _ ht H1 hl (hp.hole hE ht)

/-- **The cut of an even level, read from the other pieces**: the outside is a function of `dat`, the inside is the core of the disk at another root. -/
theorem even_reader (H : RoundLaw R) (hE : EvenStep R) (C : CutReader 0) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (he : Even σ.length)
    (hT1 : ∀ n y y' L L' z z' O I I' t z₁ z₁' O₁ O₁' I₁ I₁', t ∈ Ico (0 : ℝ) 1 → Hole n y L z O I → Hole n y' L' z' O I' →
      AtLabel L z I t z₁ → AtLabel L' z' I' t z₁' → Hole n y L z₁ O₁ I₁ → Hole n y' L' z₁' O₁' I₁' → O₁ = O₁')
    {T : Core × ℝ → Core} {ET : Set Core} (fT : Full ET)
    (dT : ∀ I ∈ ET, ∀ n y L z O t z₁ O₁ I₁, t ∈ Ico (0 : ℝ) 1 → Hole n y L z O I → AtLabel L z I t z₁ → Hole n y L z₁ O₁ I₁ → I₁ = T (I, t)) :
    ∃ h : Dat × ℝ → Rim, Measurable h ∧ ∀ᵐ p ∂markedLaw.restrict (At s σ), (view R p ∈ C.good ∧ incl s σ p 1 ∈ flat (C.loop (view R p)).trace) ∧
      ∀ᵐ t ∂rootLaw, C.at' (view R p) (incl s σ p 1) t = (h (dat s σ p.1, t), T (view R (content s σ p), t)) := by
  have := H.sfin
  have := dat_sep
  obtain ⟨E, hE1, hE2⟩ := hE
  have hE : EvenAt R E s σ := hE2 s σ hσ he
  obtain ⟨mAt, mdat, mcore, k, mk, hk⟩ := H.mcell s σ hσ
  have hgood : ∀ᵐ p ∂markedLaw.restrict (At s σ), EvenGood R C E ET k s σ p := by
    filter_upwards [ae_restrict_of_ae hE1, ae_restrict_mem₀ mAt, ae_restrict_of_ae (H.view_ae C.full), H.cell_ae fT hσ, hk] with p h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5 1 (Or.inr rfl)⟩
  have mfst : AEMeasurable (fun q : MDuo × ℝ => view R q.1) ((markedLaw.restrict (At s σ)).prod rootLaw) :=
    (H.mview.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have mg : AEMeasurable (fun q : MDuo × ℝ => (C.at' (view R q.1) (k (q.1, 1)) q.2).1) ((markedLaw.restrict (At s σ)).prod rootLaw) :=
    measurable_fst.comp_aemeasurable (C.measurable_at.comp_aemeasurable
      ((mfst.prodMk (mk.comp (measurable_fst.prodMk measurable_const)).aemeasurable).prodMk measurable_snd.aemeasurable))
  have mf : AEMeasurable (fun q : MDuo × ℝ => (dat s σ q.1.1, q.2)) ((markedLaw.restrict (At s σ)).prod rootLaw) :=
    (mdat.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
  have hae : ∀ᵐ q ∂(markedLaw.restrict (At s σ)).prod rootLaw, q ∈ {q : MDuo × ℝ | EvenGood R C E ET k s σ q.1 ∧ q.2 ∈ Ico (0 : ℝ) 1} :=
    (Measure.quasiMeasurePreserving_fst.ae hgood).and (Measure.quasiMeasurePreserving_snd.ae root_ae)
  obtain ⟨h, mh, hh⟩ := factor mf mg hae (by
    rintro ⟨p, t⟩ ⟨hp, ht⟩ ⟨p', t'⟩ ⟨hp', -⟩ heq
    obtain ⟨hd, rfl⟩ : dat s σ p.1 = dat s σ p'.1 ∧ t = t' := Prod.ext_iff.1 heq
    show (C.at' (view R p) (k (p, 1)) t).1 = (C.at' (view R p') (k (p', 1)) t).1
    rw [hp.ch, hp'.ch]
    exact hp.same hE hT1 hp' ht hd)
  refine ⟨h, mh, ?_⟩
  filter_upwards [hgood, Measure.ae_ae_of_ae_prod hh] with p hp hpt
  refine ⟨⟨hp.vw, (hp.start hE).1⟩, ?_⟩
  filter_upwards [hpt, root_ae] with t h1 h2
  have h1' : (C.at' (view R p) (k (p, 1)) t).1 = h (dat s σ p.1, t) := h1
  rw [hp.ch] at h1'
  exact Prod.ext h1' (hp.inner hE dT h2)

/-- The mean over a fresh core does not see the root. -/
theorem turn_int {T : Core × ℝ → Core} (mT : Measurable T) {m : ℝ} (hm : 0 < m) (lT : ∀ t ∈ Ico (0 : ℝ) 1, (coreLaw m).map (fun I => T (I, t)) = coreLaw m)
    {a : ℝ → ℝ≥0∞} {b : Core → ℝ≥0∞} (ma : Measurable a) (mb : Measurable b) :
    ∫⁻ y, (∫⁻ t, a t * b (T (y, t)) ∂rootLaw) ∂coreLaw m = (∫⁻ t, a t ∂rootLaw) * ∫⁻ y, b y ∂coreLaw m := by
  have mx : Measurable fun q : Core × ℝ => a q.2 * b (T (q.1, q.2)) := (ma.comp measurable_snd).mul (mb.comp mT)
  rw [lintegral_lintegral_swap mx.aemeasurable, ← lintegral_mul_const _ ma]
  refine lintegral_congr_ae ?_
  filter_upwards [root_ae] with t ht
  have mTt : Measurable fun y => T (y, t) := mT.comp (measurable_id.prodMk measurable_const)
  have mbT : Measurable fun y => b (T (y, t)) := mb.comp mTt
  rw [lintegral_const_mul _ mbT, ← lintegral_map mb mTt, lT t ht]

theorem even_form (H : RoundLaw R) (hE : EvenStep R) (hT : Turning) (C : CutReader 0) (hσ : σ ≠ []) (he : Even σ.length) :
    ∃ h : Dat × ℝ → Rim, Measurable h ∧ ∀ (Φ : ℝ × Rim → ℝ≥0∞) (G : ℝ × Core → ℝ≥0∞), Measurable Φ → Measurable G →
      ∫⁻ p in At s σ, rootMean C Φ G (tot p.1.1) (view R p) (C.base (view R p)) ∂markedLaw =
        ∫⁻ x, (S44.cell s x σ).elim 0 (fun v => (∫⁻ t, Φ (tot x.1, h (dat s σ x, t)) ∂rootLaw) * ∫⁻ y, G (tot x.1, y) ∂coreLaw (tot v.duo.1)) ∂S44.duoLaw := by
  haveI := H.sfin
  obtain ⟨hT1, T, ET, mT, fT, lT, dT⟩ := hT
  obtain ⟨h, mh, hh⟩ := even_reader H hE C hσ he hT1 fT dT
  refine ⟨h, mh, fun Φ G mΦ mG => ?_⟩
  let Ψ : Dat × Core → ℝ≥0∞ := fun q => ∫⁻ t, Φ (q.1.1, h (q.1, t)) * G (q.1.1, T (q.2, t)) ∂rootLaw
  have mΨ : Measurable Ψ := by
    have m : Measurable fun q : (Dat × Core) × ℝ => Φ (q.1.1.1, h (q.1.1, q.2)) * G (q.1.1.1, T (q.1.2, q.2)) :=
      (mΦ.comp (measurable_fst.fst.fst.prodMk (mh.comp (measurable_fst.fst.prodMk measurable_snd)))).mul
        (mG.comp (measurable_fst.fst.fst.prodMk (mT.comp (measurable_fst.snd.prodMk measurable_snd))))
    exact m.lintegral_prod_right'
  have e1 : ∫⁻ p in At s σ, rootMean C Φ G (tot p.1.1) (view R p) (C.base (view R p)) ∂markedLaw =
      ∫⁻ p in At s σ, Ψ (dat s σ p.1, view R (content s σ p)) ∂markedLaw := by
    refine lintegral_congr_ae ?_
    filter_upwards [hh] with p hp
    have m : Measurable fun q : Rim × Core => Φ (tot p.1.1, q.1) * G (tot p.1.1, q.2) :=
      (mΦ.comp (measurable_const.prodMk measurable_fst)).mul (mG.comp (measurable_const.prodMk measurable_snd))
    refine (CutReader.root_int hp.1.1 (C.mbas _ hp.1.1) hp.1.2 m).trans (lintegral_congr_ae ?_)
    filter_upwards [hp.2] with t ht
    show Φ (tot p.1.1, (C.at' (view R p) (incl s σ p 1) t).1) * G (tot p.1.1, (C.at' (view R p) (incl s σ p 1) t).2) = _
    rw [ht]; rfl
  rw [e1, H.cells s σ hσ Ψ mΨ]
  refine lintegral_congr_ae ?_
  filter_upwards [H.len] with x hx
  rcases hc : S44.cell s x σ with _ | v
  · rfl
  have hv := (hx.2.2 s σ v hc).2
  have ma : Measurable fun t => Φ (tot x.1, h (dat s σ x, t)) := mΦ.comp (measurable_const.prodMk (mh.comp (measurable_const.prodMk measurable_id)))
  have mb : Measurable fun y => G (tot x.1, y) := mG.comp (measurable_const.prodMk measurable_id)
  exact turn_int mT hv (lT _ hv) ma mb

end CriticalFK.P615
