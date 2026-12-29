import CriticalFK.P515Metric
import CriticalFK.P515Flow
import CriticalFK.P515Miss
import CriticalFK.P30RingRec
import CriticalFK.P335

/-! P515: Jordan rings of the round sphere are Jordan rings of the plane in the charts of
`P515Chart`; positivity, measurability of the extremal length and measurable exact flows. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P515
open CriticalFK.S15 CriticalFK.P30

attribute [local instance] ring_compact

/-- The chart as a continuous map. -/
def fwdC (p : ℂ) : C(ℂ, ST2.Sphere) := ⟨fwd p, continuous_fwd p⟩

/-- A closed Jordan ring does not cover the sphere. -/
theorem range_ne_univ (a : C(ClosedRing, ST2.Sphere)) (ha : Function.Injective a) :
    ¬ Function.Surjective a := by
  let u : ClosedRing := ⟨2, by norm_num⟩
  let v : ClosedRing := ⟨-2, by norm_num⟩
  have hu : ‖u.val‖ = 2 := by change ‖(2 : ℂ)‖ = 2; norm_num
  have hv : ‖v.val‖ = 2 := by change ‖(-2 : ℂ)‖ = 2; norm_num
  have huv : u ≠ v := fun e => by
    have : (2 : ℂ) = -2 := congrArg Subtype.val e
    norm_num at this
  obtain ⟨w, hw, hp⟩ : ∃ w : ClosedRing, ‖w.val‖ = 2 ∧ a w ≠ pole := by
    by_cases h : a u = pole
    · exact ⟨v, hv, fun e => huv (ha (h.trans e.symm))⟩
    · exact ⟨u, hu, h⟩
  obtain ⟨p, hp'⟩ : ∃ p, pt p = a w := ⟨val (a w), pt_val hp⟩
  refine not_surjective a ha w hw (fwdC p) (bwd p) (fun y hy => ?_) fun y hy => ?_
  · exact continuousAt_bwd (by rwa [hp'])
  · exact fwd_bwd (by rwa [hp'])

/-- Countably many finite points, dense in the plane. -/
def pts (k : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ k

theorem exists_miss (a : C(ClosedRing, ST2.Sphere)) (ha : Function.Injective a) :
    ∃ k, ∀ z, a z ≠ pt (pts k) := by
  have ho : IsOpen (range a)ᶜ := (isCompact_range a.continuous).isClosed.isOpen_compl
  have hne : ((range a)ᶜ).Nonempty := by
    rw [nonempty_compl]
    exact fun h => range_ne_univ a ha (range_eq_univ.1 h)
  have hd : DenseRange fun k => (pt (pts k) : ST2.Sphere) :=
    DenseRange.comp (OnePoint.denseRange_coe) (TopologicalSpace.denseRange_denseSeq ℂ)
      OnePoint.continuous_coe
  obtain ⟨k, hk⟩ := hd.exists_mem_open ho hne
  exact ⟨k, fun z e => hk ⟨z, e⟩⟩

/-- The ring seen in the chart which omits `p`. -/
def pull (p : ℂ) (a : C(ClosedRing, ST2.Sphere)) (h : ∀ z, a z ≠ pt p) : C(ClosedRing, ℂ) :=
  ⟨fun z => bwd p (a z), continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := bwd p) (f := a) (continuousAt_bwd (h z)) a.continuous.continuousAt⟩

theorem fwd_pull {p : ℂ} {a : C(ClosedRing, ST2.Sphere)} (h : ∀ z, a z ≠ pt p) (z : ClosedRing) :
    fwd p (pull p a h z) = a z := fwd_bwd (h z)

theorem pull_injective {p : ℂ} {a : C(ClosedRing, ST2.Sphere)} (h : ∀ z, a z ≠ pt p)
    (ha : Function.Injective a) : Function.Injective (pull p a h) := fun x y e =>
  ha (by rw [← fwd_pull h x, ← fwd_pull h y, e])

theorem continuous_pull (p : ℂ) : Continuous
    fun a : {a : C(ClosedRing, ST2.Sphere) // ∀ z, a z ≠ pt p} => pull p a.1 a.2 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  rw [continuous_iff_continuousAt]
  rintro ⟨a, z⟩
  have h : Continuous fun q : {a : C(ClosedRing, ST2.Sphere) // ∀ z, a z ≠ pt p} × ClosedRing =>
      q.1.1 q.2 :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact ContinuousAt.comp (g := bwd p) (continuousAt_bwd (a.2 z)) h.continuousAt

theorem isOpen_miss (p : ℂ) : IsOpen {a : C(ClosedRing, ST2.Sphere) | ∀ z, a z ≠ pt p} := by
  have h : {a : C(ClosedRing, ST2.Sphere) | ∀ z, a z ≠ pt p} =
      {a : C(ClosedRing, ST2.Sphere) | MapsTo a univ {pt p}ᶜ} := by
    ext a; simp [MapsTo]
  rw [h]
  exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_compl_singleton

/-- The curves through the ring, in the chart. -/
theorem through_fwd {p : ℂ} {a : C(ClosedRing, ST2.Sphere)} (h : ∀ z, a z ≠ pt p) {γ : Curve ℂ}
    (hγ : γ ∈ (JordanRing.mk (pull p a h)).through) :
    (fwdC p).comp γ ∈ (JordanRing.mk a).through := by
  have key : ∀ {S : Set ClosedRing} {u : ℂ}, u ∈ pull p a h '' S → fwd p u ∈ a '' S := by
    rintro S _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (fwd_pull h z).symm⟩
  exact ⟨key hγ.1, key hγ.2.1, fun t h0 h1 => key (hγ.2.2 t h0 h1)⟩

theorem through_bwd {p : ℂ} {a : C(ClosedRing, ST2.Sphere)} (h : ∀ z, a z ≠ pt p)
    {η : Curve ST2.Sphere} (hη : η ∈ (JordanRing.mk a).through) :
    ∃ γ ∈ (JordanRing.mk (pull p a h)).through, ∀ t, η t = fwd p (γ t) := by
  have hr : ∀ t, η t ∈ range a := by
    intro t
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · have : t = ⟨0, by norm_num⟩ := Subtype.ext h0.symm
      rw [this]; exact image_subset_range _ _ hη.1
    rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · have : t = ⟨1, by norm_num⟩ := Subtype.ext h1
      rw [this]; exact image_subset_range _ _ hη.2.1
    · exact image_subset_range _ _ (hη.2.2 t h0 h1)
  have hp : ∀ t, η t ≠ pt p := fun t => by
    obtain ⟨z, hz⟩ := hr t; rw [← hz]; exact h z
  have key : ∀ {S : Set ClosedRing} {y : ST2.Sphere}, y ∈ a '' S → bwd p y ∈ pull p a h '' S := by
    rintro S _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  refine ⟨⟨fun t => bwd p (η t), continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := bwd p) (f := η) (continuousAt_bwd (hp t)) η.continuous.continuousAt⟩,
    ⟨key hη.1, key hη.2.1, fun t h0 h1 => key (hη.2.2 t h0 h1)⟩, fun t => (fwd_bwd (hp t)).symm⟩

theorem exists_densityG : ∃ ρ, AdmissibleDensity (X := ST2.Sphere) roundArea ρ :=
  exists_density_round

/-- **The extremal length of a spherical ring is that of its picture in the plane.** -/
theorem EL_pull {p : ℂ} {a : C(ClosedRing, ST2.Sphere)} (h : ∀ z, a z ≠ pt p) :
    extremalLength (X := ST2.Sphere) roundArea (JordanRing.mk a).through =
      extremalLength volume (JordanRing.mk (pull p a h)).through := by
  refine (chartG p).extremalLength_eq exists_density_univ exists_densityG (fun γ hγ => ?_)
    fun η hη => ?_
  · exact ⟨_, through_fwd h hγ, fun t _ _ => ⟨mem_univ _, rfl⟩⟩
  · obtain ⟨γ, h1, h2⟩ := through_bwd h hη
    exact ⟨γ, h1, fun t _ _ => ⟨mem_univ _, h2 t⟩⟩

theorem EL_pos_fin (a : JordanRing ST2.Sphere) (ha : a.Jordan) :
    0 < extremalLength (X := ST2.Sphere) roundArea a.through ∧
      extremalLength (X := ST2.Sphere) roundArea a.through < ∞ := by
  obtain ⟨k, hk⟩ := exists_miss a.map ha
  have h := reciprocity.2 ⟨pull _ a.map hk⟩ (pull_injective hk ha)
  rw [show a.through = (JordanRing.mk a.map).through from rfl, EL_pull hk]
  exact ⟨h.1, h.2.1⟩

/-- The Jordan rings form a Borel set (as in P335, for the sphere). -/
theorem measurableSet_injective_sphere :
    @MeasurableSet C(ClosedRing, ST2.Sphere) (borel _) {a | Function.Injective a} := by
  let _ : MeasurableSpace C(ClosedRing, ST2.Sphere) := borel _
  have _ : BorelSpace C(ClosedRing, ST2.Sphere) := ⟨rfl⟩
  have m : MeasurableSet {a : C(ClosedRing, ST2.Sphere) |
      ∃ q ∈ {q : ClosedRing × ClosedRing | q.1 ≠ q.2}, a q.1 = a q.2} := by
    refine P335.measurableSet_exists_sigma
      (f := fun x : C(ClosedRing, ST2.Sphere) × (ClosedRing × ClosedRing) => x.1 x.2.1)
      (g := fun x => x.1 x.2.2) ?_ (continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst))
      (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd))
    simpa only [inter_univ] using P335.isSigmaCompact_open_inter_closed
      (isOpen_ne_fun continuous_fst continuous_snd) isClosed_univ
  convert m.compl using 1
  ext a
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and]
  exact ⟨fun h q hq e => hq (h e), fun h x y e => by_contra fun hne => h (x, y) hne e⟩

/-- Measurability on countably many pieces. -/
theorem measurable_pieces {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (κ : α → ℕ)
    (hκ : ∀ k, MeasurableSet {x | κ x = k}) (f : α → β)
    (hf : ∀ k, Measurable fun x : {x // κ x = k} => f x.1) : Measurable f := by
  intro s hs
  have : f ⁻¹' s = ⋃ k, Subtype.val '' ((fun x : {x // κ x = k} => f x.1) ⁻¹' s) := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun k => (hκ k).subtype_image (hf k hs)

/-- **Exact flows in random spherical rings, chosen measurably**, on every measurable space. -/
theorem sphere_ring_flow {Ω : Type*} [MeasurableSpace Ω] (a : Ω → JordanRing ST2.Sphere)
    (ha : Measurable a) (hJ : ∀ ω, (a ω).Jordan) :
    Measurable (fun ω => extremalLength (X := ST2.Sphere) roundArea (a ω).through) ∧
    ∃ Q : Ω → Measure (Curve ST2.Sphere), Measurable Q ∧
      ∀ ω, IsProbabilityMeasure (Q ω) ∧ Q ω (a ω).through = 1 ∧
        ∃ σ : ST2.Sphere → ℝ≥0∞, IsTrafficDensity roundArea (Q ω) σ ∧
          energy roundArea σ = extremalLength (X := ST2.Sphere) roundArea (a ω).through := by
  classical
  let _ : MeasurableSpace C(ClosedRing, ST2.Sphere) := borel _
  have _ : BorelSpace C(ClosedRing, ST2.Sphere) := ⟨rfl⟩
  have hm : Measurable fun ω => (a ω).map := (comap_measurable JordanRing.map).comp ha
  have hex := fun ω => exists_miss (a ω).map (hJ ω)
  let κ : Ω → ℕ := fun ω => Nat.find (hex ω)
  have hκs : ∀ ω z, (a ω).map z ≠ pt (pts (κ ω)) := fun ω => Nat.find_spec (hex ω)
  have hκm : Measurable κ := measurable_find hex fun k => hm (isOpen_miss (pts k)).measurableSet
  have hκ : ∀ k, MeasurableSet {ω | κ ω = k} := fun k => hκm (measurableSet_singleton k)
  let b : Ω → JordanRing ℂ := fun ω => ⟨pull _ (a ω).map (hκs ω)⟩
  have hb : Measurable b := by
    refine measurable_comap_iff.2 ?_
    refine @measurable_pieces _ _ _ (borel C(ClosedRing, ℂ)) κ hκ _ fun k => ?_
    let j : {ω // κ ω = k} → {f : C(ClosedRing, ST2.Sphere) // ∀ z, f z ≠ pt (pts k)} :=
      fun ω => ⟨(a ω.1).map, by have := hκs ω.1; rwa [ω.2] at this⟩
    have hj : Measurable j := (hm.comp measurable_subtype_coe).subtype_mk
    have hc : @Measurable _ _ _ (borel C(ClosedRing, ℂ))
        fun f : {f : C(ClosedRing, ST2.Sphere) // ∀ z, f z ≠ pt (pts k)} => pull _ f.1 f.2 :=
      (continuous_pull (pts k)).measurable
    have e : (fun x : {ω // κ ω = k} => (JordanRing.map ∘ b) x.1) =
        (fun f : {f : C(ClosedRing, ST2.Sphere) // ∀ z, f z ≠ pt (pts k)} =>
          pull _ f.1 f.2) ∘ j := by
      funext ω
      ext z
      change bwd (pts (κ ω.1)) ((a ω.1).map z) = bwd (pts k) ((a ω.1).map z)
      rw [ω.2]
    rw [e]
    exact hc.comp hj
  have hbJ : ∀ ω, (b ω).Jordan := fun ω => pull_injective (hκs ω) (hJ ω)
  have hEL : ∀ ω, extremalLength (X := ST2.Sphere) roundArea (a ω).through =
      extremalLength volume (b ω).through := fun ω => EL_pull (hκs ω)
  obtain ⟨Q, σ, hQ, hσ, h⟩ := P335.measurable_ring_flow b hb hbJ
  constructor
  · have e : (fun ω => extremalLength (X := ST2.Sphere) roundArea (a ω).through) =
        fun ω => ∫⁻ z, (σ ω z) ^ 2 := funext fun ω => (hEL ω).trans (h ω).2.2.2.symm
    rw [e]
    exact (hσ.pow_const 2).lintegral_prod_right'
  · have hΦ : ∀ k, Measurable fun γ : Curve ℂ => (fwdC (pts k)).comp γ := fun k =>
      (ContinuousMap.continuous_postcomp _).measurable
    refine ⟨fun ω => (Q ω).map fun γ => (fwdC (pts (κ ω))).comp γ, ?_, fun ω => ?_⟩
    · refine measurable_pieces κ hκ _ fun k => ?_
      have e : (fun x : {ω // κ ω = k} => (Q x.1).map fun γ => (fwdC (pts (κ x.1))).comp γ) =
          fun x : {ω // κ ω = k} => (Q x.1).map fun γ => (fwdC (pts k)).comp γ := by
        funext x; rw [x.2]
      rw [e]
      exact (Measure.measurable_map _ (hΦ k)).comp (hQ.comp measurable_subtype_coe)
    · obtain ⟨h1, h2, h3, h4⟩ := h ω
      have hP : IsProbabilityMeasure ((Q ω).map fun γ => (fwdC (pts (κ ω))).comp γ) :=
        (Measure.isProbabilityMeasure_map_iff (hΦ _).aemeasurable).2 h1
      refine ⟨hP, le_antisymm prob_le_one ?_, ?_⟩
      · calc (1 : ℝ≥0∞) = Q ω (b ω).through := h2.symm
          _ ≤ Q ω ((fun γ => (fwdC (pts (κ ω))).comp γ) ⁻¹' (a ω).through) :=
              measure_mono fun γ hγ => through_fwd (hκs ω) hγ
          _ ≤ _ := Measure.le_map_apply (hΦ _).aemeasurable _
      · obtain ⟨τ, h5, h6⟩ := flow_transfer (chartG (pts (κ ω))) (fwdC (pts (κ ω)))
          (fun _ => rfl) (continuous_lam _) (fun _ => rfl) h3
        exact ⟨τ, h5, h6.trans (h4.trans (hEL ω).symm)⟩

end CriticalFK.P515
