import CriticalFK.P467Cut

/-! P467, part 14: one cut as a statement `CI`: given the lengths and labels of all pieces, the pieces (with "no piece" as a value) are independent. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

/-- Label and lengths. -/
abbrev LP := Option (ℝ × (ℝ × ℝ))

/-- The law of a piece whose label and lengths are `o`. -/
def ko (W : ℝ) (b : Steps) (o : LP) : Measure (Option Duo) := o.elim (Measure.dirac none) fun q => (kd W b q.2).map some

theorem measurable_ko (W : ℝ) (b : Steps) [IsProbabilityMeasure b.law] : Measurable (ko W b) := by
  have h : Measurable fun q : (ℝ × (ℝ × ℝ)) × LP => (kd W b q.1.2).map (some : Duo → Option Duo) :=
    (Measure.measurable_map _ measurable_some).comp ((measurable_kd W b).comp measurable_fst.snd)
  exact meas_elim (o := fun o : LP => o) (c := fun _ => Measure.dirac none) (f := fun q => (kd W b q.1.2).map some) measurable_id measurable_const h

instance (W : ℝ) (b : Steps) [IsProbabilityMeasure b.law] (o : LP) : IsProbabilityMeasure (ko W b o) := by
  cases o with
  | none => exact Measure.dirac.isProbabilityMeasure
  | some q => exact (Measure.isProbabilityMeasure_map_iff measurable_some.aemeasurable).2 inferInstance

theorem ko_none (W : ℝ) (b : Steps) {F : Option Duo → ℝ≥0∞} (hF : Measurable F) : ∫⁻ y, F y ∂ko W b none = F none := lintegral_dirac' _ hF
theorem ko_some (W : ℝ) (b : Steps) {F : Option Duo → ℝ≥0∞} (hF : Measurable F) (q : ℝ × (ℝ × ℝ)) :
    ∫⁻ y, F y ∂ko W b (some q) = ∫⁻ x, F (some x) ∂kd W b q.2 := lintegral_map hF measurable_some

theorem measurable_omap {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {f : A → B} (hf : Measurable f) : Measurable (Option.map f) := by
  have h := meas_elim (o := fun o : Option A => o) (c := fun _ => (none : Option B)) (f := fun q => some (f q.1)) measurable_id measurable_const
    (measurable_some.comp (hf.comp measurable_fst))
  refine (congrArg Measurable (funext fun o => ?_)).mp h
  cases o <;> rfl

/-- The data of a cut. -/
def l1 (L : HField → Curve) (t : Side → Side) (x : Duo) : Side → Lns := fun s => lnsD (rw' L t x s)
/-- The pieces of a cut. -/
def r1 (L : HField → Curve) (t : Side → Side) (i : Side × ℕ) (x : Duo) : Option Duo := (rw' L t x i.1 i.2).map Prod.snd

variable {M : Measure HField} {P : Measure HField} {L : HField → Curve} {pd : Side → Steps} {t : Side → Side} {W : Side → ℝ}

theorem measurable_rw (mL : Measurable L) (s : Side) : Measurable fun x => rw' L t x s :=
  (measurable_row s (t s)).comp (measurable_id.prodMk (mL.comp measurable_snd))
theorem measurable_l1 (mL : Measurable L) : Measurable (l1 L t) := measurable_pi_iff.2 fun s => measurable_lnsD.comp (measurable_rw mL s)
theorem measurable_r1 (mL : Measurable L) (i : Side × ℕ) : Measurable (r1 L t i) :=
  (measurable_omap measurable_snd).comp ((measurable_pi_apply i.2).comp (measurable_rw mL i.1))

/-- **One cut**: given labels and lengths the pieces are independent. -/
theorem OneCut.ci (h : OneCut M P L pd t W) : CI (M.prod P) (l1 L t) (r1 L t) fun i l => ko (W i.1) (pd i.1) (l i.1 i.2) := by
  intro S F g hg hF
  have := h.bp
  let e : (Side → Lns) → Side × ℕ → ℝ≥0∞ := fun l i => (l i.1 i.2).elim (F i none) fun _ => 1
  have me : ∀ i, Measurable fun l => e l i := fun i =>
    meas_elim (o := fun l : Side → Lns => l i.1 i.2) (c := fun _ => F i none) (f := fun _ => 1)
      ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1)) measurable_const measurable_const
  let g' : (Side → Lns) → ℝ≥0∞ := fun l => g l * ∏ i ∈ S, e l i
  have mg : Measurable g' := hg.mul (Finset.measurable_fun_prod _ fun i _ => me i)
  have mF : ∀ i, Measurable fun y : Duo => F i (some y) := fun i => (hF i).comp measurable_some
  have key := h.test mg S (F := fun i y => F i (some y)) mF
  refine Eq.trans (lintegral_congr fun x => ?_) (key.trans (lintegral_congr fun x => ?_))
  · show g (l1 L t x) * _ = (g (l1 L t x) * _) * _
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    show F i ((rw' L t x i.1 i.2).map Prod.snd) = (((rw' L t x i.1).map fun y => sideLens 2 y.1) i.2).elim (F i none) (fun _ => 1) * _
    rw [elim_map]
    cases rw' L t x i.1 i.2 with
    | none => exact (mul_one _).symm
    | some q => exact (one_mul _).symm
  · show (g (l1 L t x) * _) * _ = g (l1 L t x) * _
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    show (((rw' L t x i.1).map fun y => sideLens 2 y.1) i.2).elim (F i none) (fun _ => 1) * _ = ∫⁻ y, F i y ∂ko (W i.1) (pd i.1) (((rw' L t x i.1).map fun y => sideLens 2 y.1) i.2)
    rw [elim_map]
    cases hq : rw' L t x i.1 i.2 with
    | none => rw [map_none hq, ko_none _ _ (hF i)]; exact mul_one _
    | some q => rw [map_eq hq, ko_some _ _ (hF i)]; exact one_mul _

/-! ## Localisation at the lengths of the bead -/

theorem int_kd {b : Steps} [IsProbabilityMeasure b.law] {W : ℝ} (hW : W23 W) {F : Duo → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂((beadLaw 2 W).map nrm).prod b.law = ∫⁻ p, ∫⁻ x, F x ∂kd W b p ∂rho W := by
  have m1 : Measurable fun h : HField => ∫⁻ ψ, F (h, ψ) ∂b.law := hF.lintegral_prod_right'
  rw [lintegral_prod _ hF.aemeasurable, lintegral_map m1 measurable_nrm]
  refine (int_rho hW (F := fun h => ∫⁻ ψ, F (nrm h, ψ) ∂b.law) (m1.comp measurable_nrm)).trans (lintegral_congr fun p => ?_)
  unfold kd
  rw [lintegral_prod _ hF.aemeasurable, lintegral_map m1 measurable_nrm]

/-- What holds for almost every bead holds under `kd` for almost all lengths. -/
theorem ae_kd {b : Steps} [IsProbabilityMeasure b.law] {W : ℝ} (hW : W23 W) {p : Duo → Prop} (h : ∀ᵐ x ∂((beadLaw 2 W).map nrm).prod b.law, p x) :
    ∀ᵐ q ∂rho W, ∀ᵐ x ∂kd W b q, p x := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 := int_kd (b := b) hW (measurable_one.indicator hNm)
  rw [lintegral_indicator_one hNm, h0] at h1
  have m1 : Measurable fun q => ∫⁻ x, N.indicator (1 : Duo → ℝ≥0∞) x ∂kd W b q := (Measure.measurable_lintegral (measurable_one.indicator hNm)).comp (measurable_kd W b)
  filter_upwards [(lintegral_eq_zero_iff m1).1 h1.symm] with q hq
  have h2 : kd W b q N = 0 := by rw [← lintegral_indicator_one hNm]; exact hq
  exact ae_iff.2 (measure_mono_null hN h2)

theorem kd_sl {b : Steps} [IsProbabilityMeasure b.law] {W : ℝ} (hW : W23 W) : ∀ᵐ q ∂rho W, ∀ᵐ x ∂kd W b q, sideLens 2 x.1 = q := by
  filter_upwards [ae_sl hW, ae_kb hW (ae_G hW)] with q h1 h2
  have h3 : ∀ᵐ h ∂(kb W q).map nrm, sideLens 2 h = q := by
    refine S34J1.ae_map' measurable_nrm ?_
    filter_upwards [h1, h2] with h a b using by rw [sl_nrm b, a]
  exact Measure.quasiMeasurePreserving_fst.ae h3

/-- A `CI` for a bead with free lengths holds for almost all lengths, if the data know the lengths. -/
theorem ci_local {b : Steps} [IsProbabilityMeasure b.law] {W : ℝ} (hW : W23 W) {A B J : Type} [MeasurableSpace A] [MeasurableSpace B] {Λ : Duo → A} {R : J → Duo → B}
    {κ : J → A → Measure B} (mΛ : Measurable Λ) (mR : ∀ j, Measurable (R j)) (mκ : ∀ j, Measurable (κ j)) (h : CI (((beadLaw 2 W).map nrm).prod b.law) Λ R κ)
    {T : A → ℝ × ℝ} (mT : Measurable T) (hT : ∀ᵐ x ∂((beadLaw 2 W).map nrm).prod b.law, T (Λ x) = sideLens 2 x.1) (S : Finset J) (F : J → B → ℝ≥0∞) (g : A → ℝ≥0∞)
    (hg : Measurable g) (hF : ∀ j, Measurable (F j)) : ∀ᵐ q ∂rho W, Test (kd W b q) Λ R κ S F g := by
  have := sigma_rho hW
  have mX : Measurable fun x => g (Λ x) * ∏ j ∈ S, F j (R j x) := (hg.comp mΛ).mul (Finset.measurable_fun_prod _ fun j _ => (hF j).comp (mR j))
  have mY : Measurable fun x => g (Λ x) * ∏ j ∈ S, ∫⁻ y, F j y ∂κ j (Λ x) :=
    (hg.comp mΛ).mul (Finset.measurable_fun_prod _ fun j _ => (meas_int (mκ j) (hF j)).comp mΛ)
  have mI : ∀ {X : Duo → ℝ≥0∞}, Measurable X → Measurable fun q => ∫⁻ x, X x ∂kd W b q := fun hX => (Measure.measurable_lintegral hX).comp (measurable_kd W b)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (mI mX) (mI mY) fun C hC _ => ?_
  have loc : ∀ {X : Duo → ℝ≥0∞}, Measurable X → ∫⁻ q in C, ∫⁻ x, X x ∂kd W b q ∂rho W = ∫⁻ x, C.indicator 1 (T (Λ x)) * X x ∂((beadLaw 2 W).map nrm).prod b.law := fun {X} hX => by
    have m1 : Measurable fun x : Duo => C.indicator (1 : ℝ × ℝ → ℝ≥0∞) (sideLens 2 x.1) * X x := ((measurable_one.indicator hC).comp (measurable_sl.comp measurable_fst)).mul hX
    rw [lintegral_congr_ae (hT.mono fun x hx => show C.indicator (1 : ℝ × ℝ → ℝ≥0∞) (T (Λ x)) * X x = C.indicator 1 (sideLens 2 x.1) * X x by rw [hx]),
      int_kd hW m1, ← lintegral_indicator hC]
    refine lintegral_congr_ae ?_
    filter_upwards [kd_sl (b := b) hW] with q hq
    rw [lintegral_congr_ae (hq.mono fun x hx => show C.indicator (1 : ℝ × ℝ → ℝ≥0∞) (sideLens 2 x.1) * X x = C.indicator 1 q * X x by rw [hx]), lintegral_const_mul _ hX]
    by_cases hq' : q ∈ C <;> simp [hq']
  rw [loc mX, loc mY]
  have h1 := h S F (fun l => C.indicator 1 (T l) * g l) (((measurable_one.indicator hC).comp mT).mul hg) hF
  unfold Test at h1
  simpa only [mul_assoc] using h1

end CriticalFK.P467
