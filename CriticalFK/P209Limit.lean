import CriticalFK.P209Single
import CriticalFK.P209PickEx

/-! P209: almost surely, for every wall and every rational frame, the characters of the field on
the first good tests converge to the character of the datum of the side. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P209
open S10

/-- The limit statement for one wall. -/
def Limit (J : AuxiliaryField) (W : Wall) : Prop :=
  ∀ (f : Frame) (s : Side), pt f.q ∈ W.side s → ∀ i : ℕ → ℕ, (∀ n, First n f W.loop (i n)) →
    Tendsto (fun n => J.character (en (i n)).φ) atTop (𝓝 (cis (W.datum s)))

theorem side_sub (W : Wall) (s : Side) : W.side s ⊆ W.loop.traceᶜ := by
  cases s with
  | left => exact connectedComponentIn_subset _ _
  | right => exact sdiff_subset

/-- A connected set off the loop with a point in a side lies in the side. -/
theorem conn_side {W : Wall} {s : Side} {S : Set Sph} (hS : IsPreconnected S)
    (hd : S ⊆ W.loop.traceᶜ) {x : Sph} (hx : x ∈ S) (hxs : x ∈ W.side s) : S ⊆ W.side s := by
  have key : ∀ y ∈ S, y ∈ W.left → S ⊆ W.left := fun y hy hyl => by
    have h1 : W.left = connectedComponentIn W.loop.traceᶜ y := connectedComponentIn_eq hyl
    rw [h1]; exact hS.subset_connectedComponentIn hy hd
  cases s with
  | left => exact key x hx hxs
  | right =>
    refine fun y hy => ⟨hd hy, fun hyl => ?_⟩
    exact hxs.2 (key y hy hyl hx)

theorem nook_side {f : Frame} {W : Wall} {s : Side} (hq : pt f.q ∈ W.side s) :
    points (nook f W.loop) ⊆ points (sideWindow W s) := by
  refine interior_maximal (fun w hw => ?_) (nook f W.loop).isOpen
  have hne : f.q ∈ points (nook f W.loop) :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)
  have h1 : IsPreconnected (pt '' points (nook f W.loop)) :=
    (nook_conn f W.loop).image pt hcoe.continuous.continuousOn
  exact conn_side h1 (by rintro _ ⟨y, hy, rfl⟩; exact (nook_sub f W.loop hy).1) ⟨_, hne, rfl⟩ hq
    ⟨w, hw, rfl⟩

theorem side_disj (W : Wall) (s : Side) :
    Disjoint (points (sideWindow W s)) (P39.planeTrace W.loop) :=
  disjoint_left.2 fun _ hw hT => side_sub W s (interior_subset (s := pt ⁻¹' W.side s) hw) hT

def Ev (f : Frame) (s : Side) (B : Set Wall) (n : ℕ) (k : ℕ × ℤ) : Set Wall :=
  B ∩ ({W | pt f.q ∈ W.side s} ∩ ({W | First n f W.loop k.1} ∩ {W | W.level = k.2}))

theorem measurableSet_Ev (f : Frame) (s : Side) {B : Set Wall} (hB : MeasurableSet B) (n : ℕ)
    (k : ℕ × ℤ) : MeasurableSet (Ev f s B n k) :=
  MeasurableSet.inter hB (MeasurableSet.inter (measurableSet_side _ _)
    (MeasurableSet.inter (measurableSet_first _ _ _)
      (measurableSet_preimage measurable_level (measurableSet_singleton k.2))))

theorem Ev_disj (f : Frame) (s : Side) (B : Set Wall) (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun k => (Prod.snd ⁻¹' Ev f s B n k : Set PalmSample)) := by
  intro k k' hk
  refine disjoint_left.2 fun x hx hx' => hk ?_
  obtain ⟨-, -, h1, h2⟩ := hx
  obtain ⟨-, -, h3, h4⟩ := hx'
  refine Prod.ext ?_ (h2.symm.trans h4)
  rcases lt_trichotomy k.1 k'.1 with h | h | h
  · exact (h3.2 _ h h1.1).elim
  · exact h
  · exact (h1.2 _ h h3.1).elim

/-- The square error on one piece. -/
def err (s : Side) (k : ℕ × ℤ) (x : PalmSample) : ℝ≥0∞ :=
  ENNReal.ofReal (‖x.1.1.character (en k.1).φ - cis (sideHeight (integerHeight k.2) s)‖ ^ 2)

theorem err_le (hb : U6_1b) (p : Bool) (f : Frame) (s : Side) {B : Set Wall} (hB : MeasurableSet B)
    (hfin : wallCampbell (preliminaryLaw p) (Prod.snd ⁻¹' B) < ∞) (n : ℕ) (k : ℕ × ℤ) :
    ∫⁻ x in Prod.snd ⁻¹' Ev f s B n k, err s k x ∂wallCampbell (preliminaryLaw p) ≤
      ENNReal.ofReal ((1 / 4) ^ n) *
        wallCampbell (preliminaryLaw p) (Prod.snd ⁻¹' Ev f s B n k) := by
  by_cases hm : mass (en k.1).φ = 1
  · refine single hb p (measurableSet_Ev f s hB n k)
      ((measure_mono (preimage_mono inter_subset_left)).trans_lt hfin) hm (q := f.q)
      (fun W hW => hW.2.1) (fun W hW => ?_) (fun W hW => ?_) fun W hW hWv => ?_
    · show sideHeight (integerHeight W.level) s = _
      rw [show W.level = k.2 from hW.2.2.2]
    · exact (hW.2.2.1.1.2.2.1).trans (nook_side hW.2.1)
    · exact good_cov hW.2.2.1.1 (sideWindow_adm hWv s)
        ((hW.2.2.1.1.2.2.1).trans (nook_side hW.2.1)) (side_disj W s)
  · have : Ev f s B n k = ∅ := eq_empty_of_forall_notMem fun W hW => hm hW.2.2.1.1.1.2.2.1
    rw [this, preimage_empty]; simp

theorem measurable_err (s : Side) (k : ℕ × ℤ) (n : ℕ) (f : Frame) {B : Set Wall}
    (hB : MeasurableSet B) :
    Measurable ((Prod.snd ⁻¹' Ev f s B n k : Set PalmSample).indicator (err s k)) := by
  by_cases hm : mass (en k.1).φ = 1
  · refine Measurable.indicator ?_ (measurableSet_over (measurableSet_Ev f s hB n k))
    exact ENNReal.measurable_ofReal.comp
      (((measurable_charAt hm).sub measurable_const).norm.pow_const 2)
  · have : Ev f s B n k = ∅ := eq_empty_of_forall_notMem fun W hW => hm hW.2.2.1.1.1.2.2.1
    rw [this, preimage_empty, indicator_empty]; exact measurable_const

theorem ae_sum_finite (hb : U6_1b) (p : Bool) (f : Frame) (s : Side) {B : Set Wall}
    (hB : MeasurableSet B) (hfin : wallCampbell (preliminaryLaw p) (Prod.snd ⁻¹' B) < ∞) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), ∑' n : ℕ, ∑' k : ℕ × ℤ,
      (Prod.snd ⁻¹' Ev f s B n k : Set PalmSample).indicator (err s k) x < ∞ := by
  set M := wallCampbell (preliminaryLaw p)
  have hm : ∀ n, Measurable fun x : PalmSample => ∑' k : ℕ × ℤ,
      (Prod.snd ⁻¹' Ev f s B n k : Set PalmSample).indicator (err s k) x := fun n =>
    Measurable.ennreal_tsum fun k => measurable_err s k n f hB
  refine ae_lt_top (Measurable.ennreal_tsum hm) (ne_of_lt ?_)
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  have h1 : ∀ n : ℕ, ∫⁻ x, ∑' k : ℕ × ℤ,
      (Prod.snd ⁻¹' Ev f s B n k : Set PalmSample).indicator (err s k) x ∂M ≤
      ENNReal.ofReal (1 / 4) ^ n * M (Prod.snd ⁻¹' B) := fun n => by
    rw [lintegral_tsum fun k => (measurable_err s k n f hB).aemeasurable]
    have hms := fun k => measurableSet_over (measurableSet_Ev f s hB n k)
    calc _ ≤ ∑' k : ℕ × ℤ, ENNReal.ofReal ((1 / 4) ^ n) * M (Prod.snd ⁻¹' Ev f s B n k) :=
          ENNReal.tsum_le_tsum fun k => by
            rw [lintegral_indicator (hms k)]; exact err_le hb p f s hB hfin n k
      _ = ENNReal.ofReal ((1 / 4) ^ n) * M (⋃ k, Prod.snd ⁻¹' Ev f s B n k) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion (Ev_disj f s B n) hms]
      _ ≤ _ := by
          rw [ENNReal.ofReal_pow (by norm_num)]
          exact mul_le_mul_right (measure_mono (iUnion_subset fun k =>
            preimage_mono inter_subset_left)) _
  refine (ENNReal.tsum_le_tsum h1).trans_lt ?_
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt ?_)) hfin
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)

theorem limit_of_sum {x : PalmSample} {f : Frame} {s : Side} {B : Set Wall} (hxB : x.2 ∈ B)
    (h : ∑' n : ℕ, ∑' k : ℕ × ℤ,
      (Prod.snd ⁻¹' Ev f s B n k : Set PalmSample).indicator (err s k) x < ∞)
    (hq : pt f.q ∈ x.2.side s) {i : ℕ → ℕ} (hi : ∀ n, First n f x.2.loop (i n)) :
    Tendsto (fun n => x.1.1.character (en (i n)).φ) atTop (𝓝 (cis (x.2.datum s))) := by
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne
  have h1 : ∀ n, ENNReal.ofReal (‖x.1.1.character (en (i n)).φ - cis (x.2.datum s)‖ ^ 2) ≤
      ∑' k : ℕ × ℤ, (Prod.snd ⁻¹' Ev f s B n k : Set PalmSample).indicator (err s k) x := fun n => by
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (i n, x.2.level))
    rw [indicator_of_mem (show x ∈ (Prod.snd ⁻¹' Ev f s B n (i n, x.2.level) : Set PalmSample) from
      ⟨hxB, hq, hi n, rfl⟩)]
    rfl
  have h2 : Tendsto (fun n => ENNReal.ofReal
      (‖x.1.1.character (en (i n)).φ - cis (x.2.datum s)‖ ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  have h4 : Tendsto (fun n => ‖x.1.1.character (en (i n)).φ - cis (x.2.datum s)‖ ^ 2) atTop (𝓝 0) := by
    refine h3.congr fun n => ?_
    show (ENNReal.ofReal _).toReal = _
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
  rw [Real.sqrt_zero] at h5
  refine h5.congr fun n => ?_
  show Real.sqrt _ = _
  rw [Real.sqrt_sq (norm_nonneg _)]

theorem campbell_limit (hb : U6_1b) (p : Bool) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), Limit x.1.1 x.2 := by
  have hσ : SigmaFinite ((wallCampbell (preliminaryLaw p)).map Prod.snd) :=
    (hb p).1.2.2.2.2.2.2.2.2.2
  let S : ℕ → Set Wall := spanningSets ((wallCampbell (preliminaryLaw p)).map Prod.snd)
  have hS : ∀ m, MeasurableSet (S m) := measurableSet_spanningSets _
  have hfin : ∀ m, wallCampbell (preliminaryLaw p) (Prod.snd ⁻¹' S m) < ∞ := fun m => by
    rw [← Measure.map_apply measurable_snd (hS m)]; exact measure_spanningSets_lt_top _ m
  have : Countable Side := Finite.to_countable
  have h : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), ∀ (m : ℕ) (f : Frame) (s : Side),
      ∑' n : ℕ, ∑' k : ℕ × ℤ,
        (Prod.snd ⁻¹' Ev f s (S m) n k : Set PalmSample).indicator (err s k) x < ∞ :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun f => ae_all_iff.2 fun s =>
      ae_sum_finite hb p f s (hS m) (hfin m)
  filter_upwards [h] with x hx f s hq i hi
  obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_spanningSets
    ((wallCampbell (preliminaryLaw p)).map Prod.snd)).symm ▸ mem_univ x.2 : x.2 ∈ ⋃ m, S m)
  exact limit_of_sum hm (hx m f s) hq hi

theorem limit_same {J : AuxiliaryField} {W V : Wall} (h : SameWall W V) (hW : Limit J W) :
    Limit J V := by
  have hside : ∀ s, V.side s = W.side s := fun s => by
    cases s with
    | left => exact h.2.1.symm
    | right => show V.loop.traceᶜ \ V.left = W.loop.traceᶜ \ W.left; rw [h.1, h.2.1]
  intro f s hq i hi
  have h1 := hW f s (hside s ▸ hq) i fun n => by rw [h.1]; exact hi n
  have h2 : W.datum s = V.datum s := by unfold Wall.datum; rw [h.2.2]
  rwa [h2] at h1

/-- Almost surely the limit statement holds for all walls of the determined system. -/
theorem walls_limit (hb : U6_1b) (hh : U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → Limit J W := by
  have h1 : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W → Limit x.1 W := by
    filter_upwards [(P208.ae_wallCampbell_iff _ fun x => Limit x.1.1 x.2).1 (campbell_limit hb p),
      (hh p).1.2.1] with x hx hs W hW
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    exact limit_same hVW (hx V hV)
  have hK : IsMarkovKernel (wallKernel p) := (hb p).2.2.1
  rw [← (hb p).2.1.2] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with J hJ
  obtain ⟨S, hS⟩ := hJ.exists
  exact hS

end CriticalFK.P209
