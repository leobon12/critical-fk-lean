import CriticalFK.P290Extr
import CriticalFK.P290Meas
import CriticalFK.P280Density

/-! P290, 34: at the critical value almost every cut disk has only good pieces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.S13V (PieceOn sumOf)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℕ → ℝ} {X : ℕ → Ω → Curve} {Y : Ω → Curve} {M : ∀ n, NSet (θ n)} {M₂ : NSet 2}

/-- Null measurable events of the cut disks are null measurable for the samples. -/
theorem smp_null (hL : Q3_lengths) {γ : ℝ} (hγ : Near γ) [IsProbabilityMeasure P] {α β : ℝ} (hα : 0 < α) {X : Ω → Curve} (hX : HasLawOn P X (trunkLaw γ))
    {D : Set Cut} (hD : NullMeasurableSet D ((beadLaw γ 2).prod (trunkLaw γ))) : NullMeasurableSet (smp γ X ⁻¹' D) (Qm α β P) := by
  obtain ⟨D', h1, h2⟩ := hD
  have h3 := smp_ae hL hγ hα (β := β) hX h2
  exact ((aem_smp hX.1).nullMeasurable h1).congr (h3.mono fun x hx => hx.symm)

theorem ae_quadrant : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), 0 < (sideLens 2 p.1).1 ∧ 0 < (sideLens 2 p.1).2 := by
  have := trunk_prob P285.near_two
  have h := (P280.Q3_density_of _ bw2 2 P285.near_two).1
  have h1 : ∀ᵐ q ∂(beadLaw 2 2).map (sideLens 2), q ∈ quadrant := by
    rw [h]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi))
  have mm : Measurable (sideLens 2) := (P287.measurable_len 2 _).ennreal_toReal.prodMk (P287.measurable_len 2 _).ennreal_toReal
  exact Measure.quasiMeasurePreserving_fst.ae (ae_of_ae_map mm.aemeasurable h1)

/-- The lower bound of the weights. -/
theorem wgt_ev {P : Measure Ω} (F : Fam P θ X Y M M₂) {α β : ℝ} (hα : 0 < α) {x : Smp Ω} (S : Sure θ X Y α β x) :
    ∀ᶠ n in atTop, ENNReal.ofReal (β⁻¹ / 2) ≤ wgt (θ n) x := by
  have h0 : 0 < x.1.1 := hα.trans_le S.len.1
  have h := wgt_tendsto (fun n => below_near (F.below n)) F.lim h0 S.disks
  rw [wgt_two h0] at h
  refine (h.eventually (lt_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 h0)).2 ?_))).mono fun n hn => hn.le
  have h1 : β⁻¹ ≤ x.1.1⁻¹ := inv_anti₀ h0 S.len.2
  have h2 : 0 < β⁻¹ := inv_pos.2 (h0.trans_le S.len.2)
  linarith

theorem Sure.tr (F : Fam P θ X Y M M₂) {α β : ℝ} (hα : 0 < α) {x : Smp Ω} (S : Sure θ X Y α β x) :
    Tr θ (fun n => (smp (θ n) (X n) x).1) (smp 2 Y x).1 := S.disks.setLen F.lim (hα.trans_le S.len.1)

theorem Sure.lens (F : Fam P θ X Y M M₂) {α β : ℝ} (hα : 0 < α) {x : Smp Ω} (S : Sure θ X Y α β x) (s : Side) :
    Tendsto (fun n => (S41.len (θ n) s (smp (θ n) (X n) x).1).toReal) atTop (𝓝 (S41.len 2 s (smp 2 Y x).1).toReal) :=
  (ENNReal.tendsto_toReal ((S.tr F hα).good₀ s).2.ne).comp ((S.tr F hα).len s)

theorem Sure.left (F : Fam P θ X Y M M₂) {α β : ℝ} (hα : 0 < α) {x : Smp Ω} (S : Sure θ X Y α β x) :
    (∀ n, (S41.len (θ n) .left (smp (θ n) (X n) x).1).toReal = x.1.1) ∧ (S41.len 2 .left (smp 2 Y x).1).toReal = x.1.1 := by
  have h0 : 0 < x.1.1 := hα.trans_le S.len.1
  constructor
  · intro n
    show (S41.len (θ n) .left (setLen (θ n) .left x.1.1 (beadShape (θ n) 2 x.1.2))).toReal = _
    rw [P280.len_setLen_self (gpos (below_near (F.below n))) (S.disks.good n .left).1 (S.disks.good n .left).2 h0, ENNReal.toReal_ofReal h0.le]
  · show (S41.len 2 .left (setLen 2 .left x.1.1 (beadShape 2 2 x.1.2))).toReal = _
    rw [P280.len_setLen_self two_pos (S.disks.good₀ .left).1 (S.disks.good₀ .left).2 h0, ENNReal.toReal_ofReal h0.le]

/-- If the right length of the limit is inside the window, the samples are admissible. -/
theorem Sure.ev_An (F : Fam P θ X Y M M₂) {α β : ℝ} (hα : 0 < α) {x : Smp Ω} (S : Sure θ X Y α β x) (h : (S41.len 2 .right (smp 2 Y x).1).toReal ∈ Ioo α β) :
    ∀ᶠ n in atTop, x ∈ An θ X α β (ENNReal.ofReal (β⁻¹ / 2)) n := by
  filter_upwards [(S.lens F hα .right).eventually (Ioo_mem_nhds h.1 h.2), wgt_ev F hα S] with n h1 h2
  refine ⟨⟨?_, h1.1.le, h1.2.le⟩, h2⟩
  show (S41.len (θ n) .left (smp (θ n) (X n) x).1).toReal ∈ Icc α β
  rw [(S.left F hα).1]; exact S.len

/-- **What every good limit sample has, almost every cut disk at the critical value has.** -/
theorem Fam.ae_crit (F : Fam P θ X Y M M₂) (I : Inp) {D₀ : Set Cut} (hD : NullMeasurableSet D₀ ((beadLaw 2 2).prod (trunkLaw 2)))
    (H₀ : ∀ (γ : ℕ → ℝ) (M' : ∀ n, NSet (γ n)) (p : ℕ → Cut) (p₀ : Cut), Smpl γ M' M₂ p p₀ → p₀ ∉ D₀) : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), p ∉ D₀ := by
  have := F.prob
  set μ := (beadLaw 2 2).prod (trunkLaw 2)
  let D : ℝ → ℝ → Set Cut := fun α β => D₀ ∩ {p | (len 2 .right p.1).toReal ∈ Ioo α β}
  have nD : ∀ α β, NullMeasurableSet (D α β) μ := fun α β =>
    hD.inter
      (((P287.measurable_len 2 .right).ennreal_toReal.comp measurable_fst) measurableSet_Ioo).nullMeasurableSet
  have key : ∀ α β : ℝ, 0 < α → α < β → ∀ᵐ p ∂μ, (len 2 .left p.1).toReal ∈ Icc α β → p ∉ D α β := fun α β hα hαβ => by
    have h0 : Qm α β P (smp 2 Y ⁻¹' D α β) = 0 := by
      by_contra hne
      obtain ⟨x, -, S, ψ, hψ, h1, h2⟩ := F.extract I hα hαβ (w := ENNReal.ofReal (β⁻¹ / 2)) (ENNReal.ofReal_pos.2 (half_pos (inv_pos.2 (hα.trans hαβ)))).ne' ENNReal.ofReal_ne_top
        (Bad := fun _ => smp 2 Y ⁻¹' D α β) (fun _ => smp_null I.hL P285.near_two hα F.lawY (nD α β)) (Z := ∅) measure_empty hne (measure_ne_top _ _)
        (Eventually.of_forall fun _ => le_rfl).frequently
      obtain ⟨N, H⟩ := h2 (hψ.tendsto_atTop.eventually (S.ev_An F hα (h1 0).2))
      exact H₀ _ _ _ _ H (h1 0).1
    obtain ⟨D', d1, d2⟩ := nD α β
    have h3 := smp_ae (P := P) I.hL P285.near_two hα (β := β) F.lawY d2
    have h4 := smp_int (P := P) I.hL P285.near_two hα (β := β) F.lawY (f := D'.indicator 1) (measurable_one.indicator d1)
    have mS : MeasurableSet {p : Cut | (len 2 .left p.1).toReal ∈ Icc α β} := ((P287.measurable_len 2 .left).ennreal_toReal.comp measurable_fst) measurableSet_Icc
    have h5 : ∫⁻ x, wgt 2 x * D'.indicator (1 : Cut → ℝ≥0∞) (smp 2 Y x) ∂Qm α β P = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h3, measure_eq_zero_iff_ae_notMem.1 h0] with x a b
      have a : smp 2 Y x ∈ D α β ↔ smp 2 Y x ∈ D' := iff_of_eq a
      rw [indicator_of_notMem (fun h => b (a.2 h)), mul_zero]
    rw [h5, lintegral_indicator_one d1, Measure.restrict_apply d1] at h4
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4, d2] with p a b c d
    have b : p ∈ D α β ↔ p ∈ D' := iff_of_eq b
    exact a ⟨b.1 d, c⟩
  have key2 : ∀ᵐ p ∂μ, ∀ k : ℕ, (len 2 .left p.1).toReal ∈ Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2) → p ∉ D (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2) := ae_all_iff.2 fun k => by
    refine key _ _ (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  filter_upwards [key2, ae_quadrant] with p h1 h2
  by_contra hn
  obtain ⟨a, b⟩ := h2
  have a : 0 < (len 2 .left p.1).toReal := a
  have b : 0 < (len 2 .right p.1).toReal := b
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max (len 2 .left p.1).toReal (len 2 .right p.1).toReal) (max (len 2 .left p.1).toReal⁻¹ (len 2 .right p.1).toReal⁻¹))
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := And.intro (max_lt_iff.1 (max_lt_iff.1 hk).1) (max_lt_iff.1 (max_lt_iff.1 hk).2)
  have hh : ∀ {x : ℝ}, 0 < x → x⁻¹ < k → 1 / ((k : ℝ) + 2) < x := fun {x} hx h => by
    rw [one_div]; exact inv_lt_of_inv_lt₀ hx (h.trans (by linarith))
  exact h1 k ⟨(hh a k3).le, by linarith⟩ ⟨hn, hh b k4, by linarith⟩

/-- **At the critical value all pieces are good.** -/
theorem Fam.good₂ (F : Fam P θ X Y M M₂) (I : Inp) : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), ∀ s, sumOf (badB M₂) (Cut.side 2 s p) = 0 := by
  refine ae_all_iff.2 fun s => ?_
  have h := F.ae_crit I (D₀ := {p | ¬ sumOf (badB M₂) (Cut.side 2 s p) = 0})
    ((aem_side P285.near_two (S13V.meas_sumOf (measurable_badB M₂)) s _).nullMeasurable (measurableSet_singleton 0).compl)
    fun γ M' p p₀ S h => h (side_zero S.good₀ (fun s q hq => S.inN₀ hq) s)
  exact h.mono fun p hp => not_not.1 hp

/-- The perimeter as a function of the surface. -/
def perB {γ : ℝ} (M : NSet γ) (b : Bead γ) : ℝ≥0∞ := lenB M .left b + lenB M .right b

theorem measurable_perB {γ : ℝ} (M : NSet γ) : Measurable (perB M) := (measurable_lenB M _).add (measurable_lenB M _)

/-- The sum of the perimeters of a list. -/
theorem sum_per {γ : ℝ} {M : NSet γ} {R : RawChain HField} (H : AllIn M R) :
    sumOf (perB M) (plainBeads γ R) = ∑' m, if m ∈ occ R then P287.per γ (fieldAt R m) else 0 := by
  rw [S13V.sumOf_beads]
  refine tsum_congr fun m => ?_
  by_cases hm : m ∈ occ R
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hm
    have h1 : fieldAt R m ∈ M.N := by rw [P285.fieldAt_eq, hp]; exact H m p hp
    rw [ite_eq_left hm, ite_eq_left (show (R m).isSome from hm)]
    unfold perB; rw [lenB_of M _ h1, lenB_of M _ h1]; rfl
  · rw [ite_eq_right hm, ite_eq_right (show ¬ (R m).isSome from hm)]

/-- **At the critical value the perimeters of the pieces have a finite sum.** -/
theorem Fam.fin₂ (F : Fam P θ X Y M M₂) (I : Inp) : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), ∀ s, sumOf (perB M₂) (Cut.side 2 s p) < ⊤ := by
  refine ae_all_iff.2 fun s => ?_
  have h := F.ae_crit I (D₀ := {p | ¬ sumOf (perB M₂) (Cut.side 2 s p) < ⊤})
    ((aem_side P285.near_two (S13V.meas_sumOf (measurable_perB M₂)) s _).nullMeasurable measurableSet_Iio.compl)
    fun γ M' p p₀ S h => h ?_
  · exact h.mono fun p hp => not_not.1 hp
  choose d h1 h2 using fun n => exists_pl (S.out n).good (γ n) s
  obtain ⟨d₀, h3, -, h4⟩ := exists_pl S.good₀ 2 s
  have L : Lists γ p p₀ s d d₀ := ⟨h1, h3⟩
  obtain ⟨ix, T⟩ := exists_track S L
  have h5 : AllIn M₂ d₀.out := (allIn_iff _).2 (h4 ▸ side_zero S.good₀ (fun s q hq => S.inN₀ hq) s)
  show sumOf (perB M₂) (p₀.side 2 s) < ⊤
  rw [h4, sum_per h5]
  exact T.per_fin S L

theorem Fam.lv₂ (F : Fam P θ X Y M M₂) (I : Inp) : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), Lv M₂ p := by
  have := trunk_prob P285.near_two
  filter_upwards [F.good₂ I, ae_two, Measure.quasiMeasurePreserving_fst.ae (P291.nice_bead 2)] with p h1 h2 h3
  exact ⟨⟨h2.1, h2.2.1, h2.2.2, fun s q hq B hB hm => P291.outer_rule hq h3.cg (F.nice _ (in_of_side h2.1 h1 hq)).cg hB hm⟩, h1⟩

theorem Fam.lv (F : Fam P θ X Y M M₂) (I : Inp) (n : ℕ) : ∀ᵐ p ∂(beadLaw (θ n) 2).prod (trunkLaw (θ n)), Lv (M n) p := by
  filter_upwards [ae_good_side I.hL I.hC I.h1 I.hm (F.below n) (F.full n), I.hm _ (F.below n)] with p h1 h2 using ⟨outer_of h2, h1⟩

end CriticalFK.P290
