import CriticalFK.P291Good
import MoT.S33P1AM

/-! P639, part 1: **the reading of a boundary length**. `Lam h` is the total critical boundary length of a field on the half-plane, read along
dyadic intervals; intervals with a mass above a small threshold are left out, so that finitely many exceptional points of the
line need not be known. `Lam` is Borel, and `lam_eq`: it is the total mass of `ν` if `ν` is, near all but finitely many points, the critical length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P639
open MoT.S03A2 MoT.S03A1B P62.Boundary P291

/-- The field has a critical length on `I`. -/
def Ev {U : Window} (I : Set ℝ) (h : Fld U) : Prop := (∀ n, EdgeEvent (sq n) I h) ∧ ∃ μ, P62.Boundary.Limit I sq h μ

theorem Ev.spec {U : Window} {I : Set ℝ} (hI : IsOpen I) {h : Fld U} (H : Ev I h) :
    P62.Boundary.Limit I sq h (S04.boundaryCritical U I h) := P62.Boundary.selected_spec hI H.2

theorem _root_.CriticalFK.P291.CG.ev {U : Window} {I : Set ℝ} {h : Fld U} (H : CG I h) : Ev I h := ⟨H.event, H.lim⟩

theorem flat_half {I : Set ℝ} (hI : IsOpen I) : FlatEdge hWin I :=
  flat_sub (J := univ) ⟨isOpen_univ, fun x _ => ⟨1, zero_lt_one, by ext z; exact and_comm⟩⟩ hI (subset_univ _)

/-- To a smaller window and a smaller edge. -/
theorem Ev.sub {U V : Window} (hVU : V ≤ U) {I J : Set ℝ} (hI : FlatEdge V I) (hIJ : I ⊆ J) {h : Fld U} (H : Ev J h) :
    Ev I (restrictField V h) ∧ S04.boundaryCritical V I (restrictField V h) = (S04.boundaryCritical U J h).restrict I := by
  obtain ⟨μ, hμ⟩ := H.2
  have h1 := limit_restrict hVU hI hIJ hμ H.1
  refine ⟨⟨fun n => (edge_loc hVU hI hIJ (H.1 n)).1, _, h1⟩, ?_⟩
  have h2 : P62.Boundary.Limit J sq h (S04.boundaryCritical U J h) := by
    have h3 : S04.boundaryCritical U J h = P62.Boundary.selected J sq h := rfl
    rw [h3]
    unfold P62.Boundary.selected P62.Boundary.reader
    split_ifs with h4
    · exact h4.choose_spec
    · exact absurd ⟨μ, hμ⟩ h4
  exact crit_eq hI.1 (limit_restrict hVU hI hIJ h2 H.1)

/-- From a smaller window to the whole half-plane. -/
theorem Ev.up {U V : Window} (hVU : V ≤ U) {I : Set ℝ} (hU : FlatEdge U I) (hI : FlatEdge V I) {h : Fld U} (H : Ev I (restrictField V h)) :
    Ev I h ∧ S04.boundaryCritical U I h = S04.boundaryCritical V I (restrictField V h) := by
  have hg n : EdgeEvent (sq n) I h := edge_glue hU (W := fun _ => V) (B := fun _ => I) (fun _ => hVU) (fun _ => hI)
    (fun x hx => mem_iUnion.2 ⟨0, hx⟩) fun _ => H.1 n
  have h1 := patch_limit hVU hI.1 hI (H.spec hI.1) hg H.1
  rw [inter_self] at h1
  have h2 : (S04.boundaryCritical V I (restrictField V h)).restrict I = S04.boundaryCritical V I (restrictField V h) :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact (H.spec hI.1).1)
  rw [h2] at h1
  exact ⟨⟨hg, _, h1⟩, crit_eq hI.1 h1⟩

/-! ## The reading -/

/-- The dyadic intervals. -/
def Dy (n : ℕ) (k : ℤ) : Set ℝ := Ioo ((k : ℝ) / 2 ^ n) ((k + 1 : ℝ) / 2 ^ n)

/-- The mass of an interval, if there is a critical length there. -/
def mass (I : Set ℝ) (h : HField) : ℝ≥0∞ := if Ev I h then S04.boundaryCritical hWin I h I else 0

def cut (t x : ℝ≥0∞) : ℝ≥0∞ := if x ≤ t then x else 0

def Lam (h : HField) : ℝ≥0∞ := ⨅ j : ℕ, liminf (fun n => ∑' k : ℤ, cut ((j : ℝ≥0∞) + 1)⁻¹ (mass (Dy n k) h)) atTop

theorem measurableSet_ev {I : Set ℝ} (hI : IsOpen I) : MeasurableSet {h : HField | Ev I h} :=
  (MeasurableSet.iInter fun n => S33P1.measurable_event (γ := sq n) hI).inter
    (exists_limit_measurable (flat_half hI) fun n => (sq_mem n).2) |>.congr (by ext h; simp [Ev])

theorem measurable_crit {I : Set ℝ} (hI : IsOpen I) : Measurable fun h : HField => S04.boundaryCritical hWin I h :=
  selected_measurable (flat_half hI) fun n => (sq_mem n).2

theorem measurable_mass {I : Set ℝ} (hI : IsOpen I) : Measurable (mass I) :=
  Measurable.ite (measurableSet_ev hI) ((Measure.measurable_coe hI.measurableSet).comp (measurable_crit hI)) measurable_const

theorem measurable_cut (t : ℝ≥0∞) : Measurable (cut t) := Measurable.ite measurableSet_Iic measurable_id measurable_const

theorem measurable_lam : Measurable Lam := by
  refine Measurable.iInf fun j => Measurable.liminf fun n => ?_
  exact Measurable.tsum fun k => (measurable_cut _).comp (measurable_mass isOpen_Ioo)

/-! ## The value -/

theorem dy_disj (n : ℕ) : Pairwise (Function.onFun Disjoint (Dy n)) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  intro a b hab
  refine Set.disjoint_left.2 fun x h1 h2 => hab ?_
  have a1 := (div_lt_iff₀ hp).1 h1.1
  have a2 := (lt_div_iff₀ hp).1 h1.2
  have b1 := (div_lt_iff₀ hp).1 h2.1
  have b2 := (lt_div_iff₀ hp).1 h2.2
  have c1 : (a : ℝ) < b + 1 := a1.trans b2
  have c2 : (b : ℝ) < a + 1 := b1.trans a2
  have d1 : a < b + 1 := by exact_mod_cast c1
  have d2 : b < a + 1 := by exact_mod_cast c2
  omega

theorem dy_cover (n : ℕ) (x : ℝ) (hx : ∀ k : ℤ, x ≠ k / 2 ^ n) : ∃ k, x ∈ Dy n k := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨⌊x * 2 ^ n⌋, ?_, ?_⟩
  · refine lt_of_le_of_ne ((div_le_iff₀ hp).2 (Int.floor_le _)) (hx _).symm
  · exact (lt_div_iff₀ hp).2 (Int.lt_floor_add_one _)

theorem dy_diam {n : ℕ} {k : ℤ} {x y : ℝ} (hx : x ∈ Dy n k) (hy : y ∈ Dy n k) : dist y x < 1 / 2 ^ n := by
  have e : ((k : ℝ) + 1) / 2 ^ n = k / 2 ^ n + 1 / 2 ^ n := by ring
  have h1 := hx.1; have h2 := hx.2; have h3 := hy.1; have h4 := hy.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem lam_eq {h : HField} {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∀ x, ν {x} = 0) {F : Set ℝ} (hF : F.Finite)
    (H : ∀ x ∉ F, ∃ I, IsOpen I ∧ x ∈ I ∧ Ev I h ∧ S04.boundaryCritical hWin I h = ν.restrict I) : Lam h = ν univ := by
  have : NullSingletonClass ν := ⟨hν⟩
  choose! O hO hxO hE hc using H
  -- an interval off the exceptional points has the right mass
  have key : ∀ D : Set ℝ, IsOpen D → Ev D h → D ∩ F = ∅ → S04.boundaryCritical hWin D h D = ν D := by
    intro D hD hDe hDF
    have hsub : D ⊆ ⋃ x : D, O x ∩ D := fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO x (fun hf => by
      have : x ∈ D ∩ F := ⟨hx, hf⟩
      rw [hDF] at this; exact this), hx⟩
    obtain ⟨T, hT, hTe⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : D => O x ∩ D) fun x => (hO x fun hf => by
      have : x.1 ∈ D ∩ F := ⟨x.2, hf⟩
      rw [hDF] at this; exact this).inter hD
    have hDs : ⋃ x ∈ T, O x.1 ∩ D = D := by
      rw [hTe]; exact subset_antisymm (iUnion_subset fun _ => inter_subset_right) hsub
    have : (S04.boundaryCritical hWin D h).restrict (⋃ x ∈ T, O x.1 ∩ D) = ν.restrict (⋃ x ∈ T, O x.1 ∩ D) := by
      refine (Measure.restrict_biUnion_congr hT).2 fun x _ => ?_
      have hx : x.1 ∉ F := fun hf => by
        have : x.1 ∈ D ∩ F := ⟨x.2, hf⟩
        rw [hDF] at this; exact this
      have ho := (hO x hx).inter hD
      have h1 := (hDe.sub le_rfl (flat_half ho) inter_subset_right).2
      have h2 := ((hE x hx).sub le_rfl (flat_half ho) inter_subset_left).2
      rw [← h1, h2, hc x hx, Measure.restrict_restrict ho.measurableSet, inter_eq_left.2 inter_subset_left]
    rw [hDs] at this
    have h3 := congrArg (fun m : Measure ℝ => m univ) this
    simpa using h3
  have hsum : ∀ (n : ℕ) (s : Finset ℤ), ∑ k ∈ s, ν (Dy n k) ≤ ν univ := fun n s => by
    rw [← measure_biUnion_finset (fun a _ b _ hab => dy_disj n hab) fun _ _ => measurableSet_Ioo]
    exact measure_mono (subset_univ _)
  have hup : ∀ (t : ℝ≥0∞) (n : ℕ), ∑' k : ℤ, cut t (mass (Dy n k) h) ≤ ν univ + hF.toFinset.card * t := by
    intro t n
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← Finset.sum_filter_add_sum_filter_not s fun k => Dy n k ∩ F = ∅]
    refine add_le_add ((Finset.sum_le_sum fun k hk => ?_).trans (hsum n (s.filter fun k => Dy n k ∩ F = ∅))) ?_
    · have hk := (Finset.mem_filter.1 hk).2
      unfold cut mass
      by_cases hE' : Ev (Dy n k) h
      · simp only [ite_eq_left hE', key (Dy n k) isOpen_Ioo hE' hk]
        split_ifs <;> simp
      · simp [ite_eq_right hE']
    · refine (Finset.sum_le_card_nsmul _ _ t fun k _ => ?_).trans ?_
      · unfold cut; split_ifs with h1
        · exact h1
        · exact zero_le
      · rw [nsmul_eq_mul]
        gcongr
        have hx : ∀ k ∈ s.filter fun k => ¬ Dy n k ∩ F = ∅, ∃ x, x ∈ Dy n k ∩ F := fun k hk =>
          nonempty_iff_ne_empty.2 (Finset.mem_filter.1 hk).2
        choose! f hf using hx
        refine Finset.card_le_card_of_injOn f (fun k hk => hF.mem_toFinset.2 (hf k hk).2) fun a ha b hb hab => ?_
        by_contra hne
        exact Set.disjoint_left.1 (dy_disj n hne) (hf a ha).1 (hab ▸ (hf b hb).1)
  have hlow : ∀ t : ℝ≥0∞, 0 < t → ∀ K : Set ℝ, IsCompact K → K ⊆ Fᶜ →
      ∀ᶠ n in atTop, ν K ≤ ∑' k : ℤ, cut t (mass (Dy n k) h) := by
    intro t ht K hK hKF
    have hsm : ∀ x : ℝ, ∃ r > 0, ν (Metric.ball x r) < t := fun x => by
      have h1 : Tendsto (fun r => ν (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 (ν {x})) := by
        have := tendsto_measure_cthickening_of_isClosed (μ := ν) (s := {x}) ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
        refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [Metric.cthickening_singleton _ (le_of_lt hr)]
      rw [hν] at h1
      obtain ⟨r, h2, h3⟩ := ((h1.eventually (gt_mem_nhds ht)).and self_mem_nhdsWithin).exists
      exact ⟨r, h3, (measure_mono Metric.ball_subset_closedBall).trans_lt h2⟩
    choose r hr hrt using hsm
    obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (c := fun x : K => O x ∩ Metric.ball x.1 (r x)) hK
      (fun x => (hO x (hKF x.2)).inter Metric.isOpen_ball)
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO x (hKF hx), Metric.mem_ball_self (hr x)⟩
    have hn : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / 2 ^ n < δ := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).eventually (gt_mem_nhds hδ)
      filter_upwards [this] with n hn
      simpa using hn
    filter_upwards [hn] with n hn
    -- every dyadic interval which meets `K` counts with its mass
    have hv : ∀ k : ℤ, ν (K ∩ Dy n k) ≤ cut t (mass (Dy n k) h) := by
      intro k
      by_cases he : (K ∩ Dy n k).Nonempty
      · obtain ⟨x, hxK, hxD⟩ := he
        obtain ⟨y, hy⟩ := hL x hxK
        have hs : Dy n k ⊆ O y ∩ Metric.ball y.1 (r y) := fun z hz => hy ((dy_diam hxD hz).trans hn)
        have h1 := (hE y (hKF y.2)).sub le_rfl (flat_half (I := Dy n k) isOpen_Ioo) fun z hz => (hs hz).1
        rw [restrict_self] at h1
        have h2 : mass (Dy n k) h = ν (Dy n k) := by
          unfold mass
          rw [ite_eq_left h1.1, h1.2, hc y (hKF y.2), Measure.restrict_restrict (show MeasurableSet (Dy n k) from measurableSet_Ioo),
            inter_eq_left.2 fun z hz => (hs hz).1]
          simp
        rw [h2]
        unfold cut
        rw [ite_eq_left ((measure_mono fun z hz => (hs hz).2).trans (hrt y).le)]
        exact measure_mono inter_subset_right
      · rw [not_nonempty_iff_eq_empty.1 he]; simp
    refine le_trans ?_ (ENNReal.tsum_le_tsum hv)
    have hN : ν (range fun k : ℤ => (k : ℝ) / 2 ^ n) = 0 := (countable_range _).measure_zero ν
    calc ν K ≤ ν ((⋃ k, K ∩ Dy n k) ∪ range fun k : ℤ => (k : ℝ) / 2 ^ n) := measure_mono fun x hx => by
          by_cases hr : x ∈ range fun k : ℤ => (k : ℝ) / 2 ^ n
          · exact Or.inr hr
          · obtain ⟨k, hk⟩ := dy_cover n x fun k e => hr ⟨k, e.symm⟩
            exact Or.inl (mem_iUnion.2 ⟨k, hx, hk⟩)
      _ ≤ ν (⋃ k, K ∩ Dy n k) + 0 := (measure_union_le _ _).trans_eq (by rw [hN])
      _ ≤ _ := by rw [add_zero]; exact measure_iUnion_le _
  have hFo : IsOpen Fᶜ := hF.isClosed.isOpen_compl
  have hFu : ν univ = ν Fᶜ := by
    rw [← union_compl_self F]
    refine le_antisymm ((measure_union_le _ _).trans_eq (by rw [hF.measure_zero, zero_add])) (measure_mono subset_union_right)
  refine le_antisymm ?_ (le_iInf fun j => ?_)
  · have hT : Tendsto (fun j : ℕ => ν univ + hF.toFinset.card * ((j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (ν univ + hF.toFinset.card * 0)) := by
      refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.natCast_ne_top _)))
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    rw [mul_zero, add_zero] at hT
    refine ge_of_tendsto' hT fun j => (iInf_le _ j).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall fun n => hup _ n)).trans_eq (liminf_const _)
  · have ht : (0 : ℝ≥0∞) < ((j : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by simp)
    rw [hFu, hFo.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKF => iSup_le fun hK => ?_
    exact le_liminf_of_le (by isBoundedDefault) (hlow _ ht K hK hKF)

end CriticalFK.P639
