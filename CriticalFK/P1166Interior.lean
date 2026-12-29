import CriticalFK.P1166Unsigned
import CriticalFK.P1166Disk

/-! The unsigned identity on bounded sides, from two finite-disk identities and
the passage of local observables to the sphere. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10 P203 P1084

attribute [local irreducible] loopChar

/-- Averaging the fair signs of the other loops of the disk. -/
def DiskCharacter (p : Bool) : Prop :=
  ∀ (R : ℕ) (B : Set S10.Wall), MeasurableSet B → diskPalm p R (Prod.snd ⁻¹' B) < ∞ →
    ∀ (s : Side) (χ : PlaneTest), tsupport χ ⊆ points (fieldBall R) → SideSupport B s χ →
    ∀ a : S10.Wall → ℂ, Measurable a → (∀ W, ‖a W‖ ≤ 1) →
      ∫ x in Prod.snd ⁻¹' B, a x.2 * cis (diskEval R χ x) ∂diskPalm p R =
        ∫ x in Prod.snd ⁻¹' B, a x.2 * levelPhase s χ x.2 *
          (loopChar χ (unmarked x.1.2) x.2.loop : ℂ) ∂diskCampbell p R

/-- The field in the bounded side of a counted disk loop is a fresh field. -/
def DiskInterior (p : Bool) : Prop :=
  ∀ (R : ℕ) (B : Set S10.Wall), MeasurableSet B → diskPalm p R (Prod.snd ⁻¹' B) < ∞ →
    ∀ (s : Side) (χ : PlaneTest), tsupport χ ⊆ points (fieldBall R) → SideSupport B s χ →
    (∀ W ∈ B, pole ∈ W.side s.opp) →
    ∀ a : S10.Wall → ℂ, Measurable a → (∀ W, ‖a W‖ ≤ 1) →
      ∫ x in Prod.snd ⁻¹' B, a x.2 * cis (diskEval R χ x) ∂diskPalm p R =
        ∫ x in Prod.snd ⁻¹' B, a x.2 * sideCharacter s χ x.2 ∂diskPalm p R

/-- The product over the loops only reads the loops near the test and `L`. -/
def LoopLocality : Prop :=
  ∀ (χ : PlaneTest) (n : ℕ), tsupport χ ⊆ points (fieldBall n) → ∀ a : S10.Wall → ℂ,
    LocalObservable n fun x => a x.2 * (loopChar χ x.1 x.2.loop : ℂ)

theorem eventually_support (χ : PlaneTest) :
    ∃ n : ℕ, ∀ m ≥ n, tsupport χ ⊆ points (fieldBall m) := by
  obtain ⟨n, hn⟩ := test_support_in_fieldBall χ
  exact ⟨n, fun m hm => hn.trans (fieldBall_mono hm)⟩

variable {p : Bool} {Q : Measure WallSample}

theorem norm_loopChar (χ : PlaneTest) (Γ : ST3.LoopCollection) (L : ST3.Loop) :
    ‖(loopChar χ Γ L : ℂ)‖ ≤ 1 := by
  have h := abs_loopChar χ Γ L
  rwa [← Real.norm_eq_abs, ← Complex.norm_real] at h

theorem norm_weight_mul {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * 1 := mul_le_mul hx hy (norm_nonneg y) zero_le_one
    _ = 1 := one_mul 1

theorem measurable_wallLoop : Measurable fun W : S10.Wall => W.loop :=
  P206.measurable_wallCode.fst

/-- The product observable with a weight depending on the wall. -/
def loopObs (χ : PlaneTest) (a : S10.Wall → ℂ) (x : ST3.LoopCollection × S10.Wall) : ℂ :=
  a x.2 * (loopChar χ x.1 x.2.loop : ℂ)

theorem measurable_loopObs (χ : PlaneTest) {a : S10.Wall → ℂ} (ha : Measurable a) :
    Measurable (loopObs χ a) := by
  have h1 : Measurable fun x : ST3.LoopCollection × S10.Wall => (x.1, x.2.loop) :=
    measurable_fst.prodMk (measurable_wallLoop.comp measurable_snd)
  have h2 : Measurable fun x : ST3.LoopCollection × S10.Wall => loopChar χ x.1 x.2.loop :=
    (measurable_loopChar χ).comp h1
  have h3 : Measurable fun x : ST3.LoopCollection × S10.Wall => (loopChar χ x.1 x.2.loop : ℂ) :=
    Complex.measurable_ofReal.comp h2
  have h4 : Measurable fun x : ST3.LoopCollection × S10.Wall => a x.2 := ha.comp measurable_snd
  exact h4.mul h3

theorem norm_loopObs (χ : PlaneTest) {a : S10.Wall → ℂ} (ha1 : ∀ W, ‖a W‖ ≤ 1)
    (x : ST3.LoopCollection × S10.Wall) : ‖loopObs χ a x‖ ≤ 1 :=
  norm_weight_mul (ha1 _) (norm_loopChar χ _ _)

theorem disk_mono {n m : ℕ} (h : n ≤ m) : S43.disk ((n : ℝ) + 1) ⊆ S43.disk ((m : ℝ) + 1) := by
  have h1 : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
  exact image_mono (Metric.ball_subset_ball (by linarith))

/-- Passage of the product observable, with an index covering window and test. -/
theorem loopChar_passage (hp : DiskPassage p Q) (hl : LoopLocality) {B : Set S10.Wall}
    (hB : DiskWindow p B) (χ : PlaneTest) {a : S10.Wall → ℂ} (ha : Measurable a)
    (ha1 : ∀ W, ‖a W‖ ≤ 1) :
    Tendsto (fun R => ∫ x in Prod.snd ⁻¹' B,
        a x.2 * (loopChar χ (unmarked x.1.2) x.2.loop : ℂ) ∂diskCampbell p R) atTop
      (𝓝 (∫ x in Prod.snd ⁻¹' B, a x.2 * (loopChar χ (unmarked x.1.2) x.2.loop : ℂ)
        ∂wallCampbell Q)) := by
  obtain ⟨n, hn⟩ := hB.bounded
  obtain ⟨m, hm⟩ := eventually_support χ
  have h1 : LocalObservable (max n m) (loopObs χ a) := hl χ _ (hm _ (le_max_right _ _)) a
  have h2 : ∀ W ∈ B, W.loop.trace ⊆ S43.disk (((max n m : ℕ) : ℝ) + 1) := fun W hW =>
    (hn W hW).trans (disk_mono (le_max_left n m))
  have h3 := hp B hB (max n m) h2 (loopObs χ a) (measurable_loopObs χ ha) (norm_loopObs χ ha1) h1
  exact h3

/-- Passage of functions of the wall alone. -/
theorem wall_passage (hp : DiskPassage p Q) {B : Set S10.Wall} (hB : DiskWindow p B)
    {a : S10.Wall → ℂ} (ha : Measurable a) (ha1 : ∀ W, ‖a W‖ ≤ 1) :
    Tendsto (fun R => ∫ x in Prod.snd ⁻¹' B, a x.2 ∂diskCampbell p R) atTop
      (𝓝 (∫ x in Prod.snd ⁻¹' B, a x.2 ∂wallCampbell Q)) := by
  obtain ⟨n, hn⟩ := hB.bounded
  exact hp B hB n hn (fun x => a x.2) (ha.comp measurable_snd) (fun x => ha1 _)
    fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem integrable_window (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    {B : Set S10.Wall} (hB : DiskWindow p B) {h : PalmSample → ℂ} (hm : Measurable h)
    (h1 : ∀ x, ‖h x‖ ≤ 1) : IntegrableOn h (Prod.snd ⁻¹' B) (wallCampbell Q) := by
  have : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact sphereWindow_finite hF hg hl hB⟩
  exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ h1)

theorem measurable_palmObs (χ : PlaneTest) {a : S10.Wall → ℂ} (ha : Measurable a) :
    Measurable fun x : PalmSample => a x.2 * (loopChar χ (unmarked x.1.2) x.2.loop : ℂ) := by
  have h2 : Measurable fun x : PalmSample => loopChar χ (unmarked x.1.2) x.2.loop :=
    (measurable_loopChar χ).comp measurable_unsign
  have h3 : Measurable fun x : PalmSample => (loopChar χ (unmarked x.1.2) x.2.loop : ℂ) :=
    Complex.measurable_ofReal.comp h2
  have h4 : Measurable fun x : PalmSample => a x.2 := ha.comp measurable_snd
  exact h4.mul h3

/-- The identity of bounded sides at one finite disk. -/
theorem disk_identity (hF : S43.U6_1a) (h2 : DiskCharacter p) (h3 : DiskInterior p) {R : ℕ}
    {B : Set S10.Wall} (hB : MeasurableSet B) (hfin : diskPalm p R (Prod.snd ⁻¹' B) < ∞)
    {s : Side} {χ : PlaneTest} (hR : tsupport χ ⊆ points (fieldBall R))
    (hs : SideSupport B s χ) (hpole : ∀ W ∈ B, pole ∈ W.side s.opp)
    {a : S10.Wall → ℂ} (ha : Measurable a) (ha1 : ∀ W, ‖a W‖ ≤ 1) :
    ∫ x in Prod.snd ⁻¹' B, a x.2 * (loopChar χ (unmarked x.1.2) x.2.loop : ℂ) ∂diskCampbell p R =
      ∫ x in Prod.snd ⁻¹' B, a x.2 * cut (zeroChar s χ x.2) ∂diskCampbell p R := by
  let a' : S10.Wall → ℂ := fun W => a W * starRingEnd ℂ (levelPhase s χ W)
  have ha' : Measurable a' :=
    ha.mul (Complex.continuous_conj.measurable.comp (measurable_levelPhase s χ))
  have ha1' (W) : ‖a' W‖ ≤ 1 :=
    norm_weight_mul (ha1 W) (by rw [RCLike.norm_conj, norm_levelPhase])
  have e2 := h2 R B hB hfin s χ hR hs a' ha' ha1'
  have e3 := h3 R B hB hfin s χ hR hs hpole a' ha' ha1'
  have e4 : ∀ W : S10.Wall, a' W * levelPhase s χ W = a W := fun W => by
    change a W * starRingEnd ℂ (levelPhase s χ W) * levelPhase s χ W = a W
    rw [mul_assoc, phase_cancel, mul_one]
  have e5 : ∀ W : S10.Wall, a' W * sideCharacter s χ W = a W * zeroChar s χ W := fun W => by
    rw [sideCharacter_eq, ← mul_assoc, e4]
  simp only [e4] at e2
  simp only [e5] at e3
  refine (e2.symm.trans e3).trans ?_
  refine (integral_marginal hF p R hB (f := fun W => a W * zeroChar s χ W)
    (ha.mul (measurable_zeroChar s χ))).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_diskCampbell_valid hF p R),
    ae_restrict_mem (hB.preimage measurable_snd)] with x hx hxB
  rw [cut_eq (norm_zeroChar hx (hs _ hxB))]

/-- The identity on bounded sides, on one window. -/
theorem window_interior (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (h2 : DiskCharacter p) (h3 : DiskInterior p) (hp : DiskPassage p Q) (hloc : LoopLocality)
    {B : Set S10.Wall} (hB : DiskWindow p B) {s : Side} {χ : PlaneTest}
    (hs : SideSupport B s χ) (hpole : ∀ W ∈ B, pole ∈ W.side s.opp)
    {a : S10.Wall → ℂ} (ha : Measurable a) (ha1 : ∀ W, ‖a W‖ ≤ 1) :
    ∫ x in Prod.snd ⁻¹' B, a x.2 * ((loopChar χ (unmarked x.1.2) x.2.loop : ℂ) -
      zeroChar s χ x.2) ∂wallCampbell Q = 0 := by
  have hBm : ∀ {X : Type} [MeasurableSpace X], MeasurableSet (Prod.snd ⁻¹' B : Set (X × S10.Wall)) :=
    hB.measurable.preimage measurable_snd
  let c : S10.Wall → ℂ := fun W => a W * cut (zeroChar s χ W)
  have hc : Measurable c := ha.mul (measurable_cut.comp (measurable_zeroChar s χ))
  have hc1 (W) : ‖c W‖ ≤ 1 := by
    exact norm_weight_mul (ha1 _) (norm_cut _)
  have hlim1 := loopChar_passage hp hloc hB χ ha ha1
  have hlim2 := wall_passage hp hB hc hc1
  obtain ⟨m, hm⟩ := eventually_support χ
  have he : (fun R => ∫ x in Prod.snd ⁻¹' B,
      a x.2 * (loopChar χ (unmarked x.1.2) x.2.loop : ℂ) ∂diskCampbell p R) =ᶠ[atTop]
      fun R => ∫ x in Prod.snd ⁻¹' B, c x.2 ∂diskCampbell p R := by
    filter_upwards [eventually_ge_atTop m] with R hR
    exact disk_identity hF h2 h3 hB.measurable (diskPalm_finite hF hB R) (hm R hR) hs hpole ha ha1
  have heq := tendsto_nhds_unique (hlim1.congr' he) hlim2
  have hm1 := measurable_palmObs χ ha
  have hi1 := integrable_window hF hg hl hB hm1 fun x =>
    norm_weight_mul (ha1 _) (norm_loopChar χ _ _)
  have hi2 : IntegrableOn (fun x : PalmSample => c x.2) (Prod.snd ⁻¹' B) (wallCampbell Q) :=
    integrable_window hF hg hl hB (hc.comp measurable_snd) fun x => hc1 _
  have hf : ∫ x in Prod.snd ⁻¹' B, a x.2 * ((loopChar χ (unmarked x.1.2) x.2.loop : ℂ) -
      zeroChar s χ x.2) ∂wallCampbell Q =
      ∫ x in Prod.snd ⁻¹' B, (a x.2 * (loopChar χ (unmarked x.1.2) x.2.loop : ℂ) - c x.2)
        ∂wallCampbell Q := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_wallCampbell_valid hg.valid), ae_restrict_mem hBm]
      with x hx hxB
    dsimp only [c]
    rw [cut_eq (norm_zeroChar hx (hs _ hxB)), mul_sub]
  rw [hf, integral_sub hi1 hi2, heq]
  exact sub_self _

/-- The bounded side of a valid pole-free wall. -/
theorem inner_side {W : S10.Wall} (hW : W.Valid) {s : Side} (hp : pole ∈ W.side s.opp) :
    pole ∉ W.side s ∧ W.side s = offRegion W.loop pole := by
  have h := P209.sides hW s
  refine ⟨fun hc => h.disj.le_bot ⟨hc, hp⟩, ?_⟩
  unfold offRegion
  rw [h.symm.compA hp, ← h.union, union_sdiff_right]
  exact h.disj.sdiff_eq_left.symm

theorem measurableSet_pole_side (s : Side) : MeasurableSet {W : S10.Wall | pole ∈ W.side s} := by
  cases s
  · exact measurableSet_pole_left
  · have h1 : MeasurableSet {W : S10.Wall | pole ∈ W.loop.trace} :=
      ((P206.measurable_wallCode.fst.prodMk measurable_const) P170.measurableSet_trace)
    exact h1.compl.inter measurableSet_pole_left.compl

/-- Exhaustion by the counting windows: the unsigned identity at the pole. -/
theorem unsignedIdentity_pole (hF : S43.U6_1a) (hg : SphereGeometry p Q)
    (hl : LocalDiskLimit p Q) (hcc : CountingControl p Q)
    (h2 : DiskCharacter p) (h3 : DiskInterior p) (hp : DiskPassage p Q) (hloc : LoopLocality) :
    UnsignedIdentity Q pole := by
  intro χ E hE hfin hs b hb hb1
  have hval := ae_wallCampbell_valid hg.valid
  have hav : ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace :=
    (P208.ae_wallCampbell_iff _ _).2 hg.avoids_pole
  have hloop : Measurable fun W : S10.Wall => W.loop := P206.measurable_wallCode.fst
  have hEm : MeasurableSet (Prod.snd ⁻¹' E : Set (ST3.LoopCollection × ST3.Loop)) :=
    hE.preimage measurable_snd
  have hg0 : Measurable fun x : ST3.LoopCollection × ST3.Loop => b x.2 * offDefect χ pole x :=
    (hb.comp measurable_snd).mul (measurable_offDefect χ pole)
  let B : Set S10.Wall := Wall.loop ⁻¹' E
  have hB : MeasurableSet B := hE.preimage hloop
  rw [loopPalm, Measure.map_apply measurable_unsign hEm] at hfin
  rw [loopPalm, setIntegral_map hEm hg0.aestronglyMeasurable measurable_unsign.aemeasurable]
  change wallCampbell Q (Prod.snd ⁻¹' B) < ∞ at hfin
  change ∫ x in (Prod.snd ⁻¹' B : Set PalmSample),
    b x.2.loop * offDefect χ pole (unmarked x.1.2, x.2.loop) ∂wallCampbell Q = 0
  obtain ⟨K, hK, hcov⟩ := hcc.2
  have hpl : MeasurableSet {W : S10.Wall | pole ∈ W.side .left} := measurableSet_pole_left
  let side : ℕ → Side := fun e => if e = 0 then .right else .left
  let C : ℕ → Set S10.Wall := fun n => K n.unpair.1 ∩
    if n.unpair.2 = 0 then {W | pole ∈ W.side .left} else {W | pole ∈ W.side .left}ᶜ
  have hC (n : ℕ) : MeasurableSet (C n) := by
    refine (hK _).1.inter ?_
    split_ifs
    · exact hpl
    · exact hpl.compl
  have hgm : Measurable fun x : PalmSample =>
      b x.2.loop * offDefect χ pole (unmarked x.1.2, x.2.loop) := hg0.comp measurable_unsign
  have hchar {x : PalmSample} (hx : x.2.Valid) (hav : pole ∉ x.2.loop.trace) (hxB : x.2 ∈ B) :
      ‖offChar χ pole x.2.loop‖ ≤ 1 := by
    have h1 : ∃ s : Side, pole ∈ x.2.side s.opp := by
      rcases P1087.univ_of_side hx .left pole with h | h | h
      · exact ⟨.right, h⟩
      · exact ⟨.left, h⟩
      · exact (hav h).elim
    obtain ⟨s, hsp⟩ := h1
    have h2 := (inner_side hx hsp).2
    have h3 := norm_zeroChar (s := s) (χ := χ) hx (by
      rw [P206.points_side, h2]
      exact (hs _ hxB).2)
    unfold zeroChar at h3
    rwa [P206.points_side, h2] at h3
  have hint : IntegrableOn (fun x : PalmSample =>
      b x.2.loop * offDefect χ pole (unmarked x.1.2, x.2.loop)) (Prod.snd ⁻¹' B)
      (wallCampbell Q) := by
    have : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    refine (integrable_const (2 : ℝ)).mono' hgm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hval, ae_restrict_of_ae hav,
      ae_restrict_mem (hB.preimage measurable_snd)] with x hx hx2 hxB
    rw [norm_mul]
    calc _ ≤ (1 : ℝ) * (1 + 1) := by
          refine mul_le_mul (hb1 _) ((norm_sub_le _ _).trans (add_le_add ?_ (hchar hx hx2 hxB)))
            (norm_nonneg _) zero_le_one
          rw [Complex.norm_real]
          exact abs_loopChar _ _ _
      _ = 2 := by norm_num
  refine integral_zero_of_cover (h := fun x : PalmSample =>
    b x.2.loop * offDefect χ pole (unmarked x.1.2, x.2.loop)) measurable_snd hB hint hC ?_ ?_
  · filter_upwards [hval, hav] with x hx hx2 _
    obtain ⟨m, hm⟩ := hcov x.2 hx hx2
    by_cases h : pole ∈ x.2.side .left
    · exact ⟨Nat.pair m 0, by simpa only [C, Nat.unpair_pair, ite_true] using ⟨hm, h⟩⟩
    · exact ⟨Nat.pair m 1, by
        simpa only [C, Nat.unpair_pair, one_ne_zero, ite_false] using ⟨hm, h⟩⟩
  · intro n A hA hAB
    let s := side n.unpair.2
    let A' : Set S10.Wall := A ∩ ({W | tsupport χ ⊆ points (sideWindow W s)} ∩
      {W | pole ∈ W.side s.opp})
    have hA' : MeasurableSet A' :=
      hA.inter ((P206.measurableSet_side χ.hasCompactSupport s).inter (measurableSet_pole_side _))
    have hwin : DiskWindow p A' := by
      refine DiskWindow.mono (B := K n.unpair.1) ⟨(hK _).1, (hK _).2.1, ?_⟩ hA'
        fun W hW => (hAB hW.1).2.1
      obtain ⟨M, hM, hb, _⟩ := (hK n.unpair.1).2.2
      exact ⟨M, hM, hb⟩
    have hsn : ∀ W ∈ A, pole ∈ W.side .left ↔ s = .right := by
      intro W hW
      have h1 := (hAB hW).2.2
      dsimp only [s, side]
      split_ifs at h1 ⊢ with h
      · exact iff_of_true h1 rfl
      · exact iff_of_false h1 (by simp)
    have hopp : ∀ W : S10.Wall, W.Valid → pole ∉ W.loop.trace →
        (pole ∈ W.side .left ↔ s = .right) → pole ∈ W.side s.opp := by
      intro W hW hWp h
      rcases P1087.univ_of_side hW .left pole with h1 | h1 | h1
      · rw [h.1 h1]
        exact h1
      · have h2 : pole ∉ W.side .left := fun h2 => (P209.sides hW .left).disj.le_bot ⟨h2, h1⟩
        have h3 : s = .left := by
          cases hs' : s
          · rfl
          · exact (h2 (h.2 hs')).elim
        rw [h3]
        exact h1
      · exact (hWp h1).elim
    have hset : (Prod.snd ⁻¹' A : Set PalmSample) =ᵐ[wallCampbell Q] Prod.snd ⁻¹' A' := by
      filter_upwards [hval, hav] with x hx hx2
      apply propext
      refine ⟨fun hxA => ?_, fun h => h.1⟩
      have hxA' : x.2 ∈ A := hxA
      have h1 := hsn _ hxA'
      refine ⟨hxA', ?_, hopp _ hx hx2 h1⟩
      change tsupport χ ⊆ points (sideWindow x.2 s)
      rw [P206.points_side, (inner_side hx (hopp _ hx hx2 h1)).2]
      exact (hs _ (hAB hxA').1).2
    rw [setIntegral_congr_set hset,
      ← window_interior hF hg hl h2 h3 hp hloc hwin (s := s) (χ := χ) (fun W hW => hW.2.1) (fun W hW => hW.2.2)
        (hb.comp hloop) (fun W => hb1 _)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hval, ae_restrict_of_ae hav,
      ae_restrict_mem (hA'.preimage measurable_snd)] with x hx hx2 hxA
    have hxA' : x.2 ∈ A' := hxA
    have h1 : zeroChar s χ x.2 = offChar χ pole x.2.loop := by
      unfold zeroChar offChar
      rw [P206.points_side, (inner_side hx hxA'.2.2).2]
    dsimp only [offDefect, Function.comp_apply]
    rw [h1]

end CriticalFK.P1166
