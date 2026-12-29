import CriticalFK.P104Rep
import CriticalFK.S05DefsStrip

/-! P105: a measurable normal form of disks with one mark. Invariant observations do not see the difference between
a good disk and its normal form, and every function of the normal form is an invariant observation. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P105
open CriticalFK.S05
open P88 (moved act autM autI)
open MoT.Anc6 (ofStrip toStrip)
open P104 (GoodD canonD testF)

variable {γ : ℝ}

/-- The disk with its mark counted twice. -/
def dbl (d : S05.D) : S05.MarkedD := (d, d.2)

theorem meas_dbl : Measurable dbl := measurable_id.prodMk measurable_snd

/-- The canonical field of a disk with one mark. -/
def cfield (γ : ℝ) (d : S05.D) : HField := P104.canon γ (S05.unitField γ d.1) (d.1.2.1 : Measure ℂ) (P104.mk1 d.2)

theorem meas_cfield (γ : ℝ) : Measurable (cfield γ) :=
  P104.measurable_canon_fam γ (u := fun d : S05.D => S05.unitField γ d.1) (m := fun d => d.1.2.1) (y := fun d => P104.mk1 d.2)
    ((P104.measurable_unitField γ).comp measurable_fst) measurable_fst.snd.fst (P104.measurable_mk1.comp measurable_snd) fun _ => P104.mk1_norm _

/-- The disk with canonical field `c`, with the mark at `1`. -/
def ofCanon (γ : ℝ) (c : HField) : S05.D := (S04.diskState γ (chg γ quantumStrip Complex.exp c), 1)

/-- The normal form. -/
def nf (γ : ℝ) (d : S05.D) : S05.D := ofCanon γ (cfield γ d)

theorem meas_nf (h : γ ≠ 2) : Measurable (nf γ) :=
  ((P91.measurable_diskState h).comp ((measurable_chg γ S06O2.conf_exp).comp (meas_cfield γ))).prodMk measurable_const

theorem cfield_eq {d : S05.D} (h : ‖d.2‖ = 1) (z : ℂ) : cfield γ d = canonD γ ((d.1, z), d.2) := by
  unfold cfield canonD
  rw [P104.mk1_eq h]

/-- Invariant observations take the same value at a good disk and at its normal form. -/
theorem nf_same (h : S04.Subcritical γ) {d : S05.D} {f : S04.StripField} (hd : d.1 = S04.diskState γ f)
    (H : P104.Fine γ (ofStrip γ f)) (hx : ‖d.2‖ = 1) {F : S05.D → ℝ≥0∞} (hF : RootInvariant γ F) : F d = F (nf γ d) := by
  set d' : S05.MarkedD := ((d.1, -d.2), d.2) with hd'
  have hne : d'.1.2 ≠ d'.2 := by
    intro h0
    have h1 : -d.2 = d.2 := h0
    have h2 : d.2 = 0 := by linear_combination (-1 / 2 : ℂ) * h1
    rw [h2, norm_zero] at hx
    exact zero_ne_one hx
  set b := (S04.arcMeasure (d'.1.1.2.2 : Measure ℂ) d'.1.2 d'.2 univ).toReal
  set m := ((d'.1.1.2.2 : Measure ℂ) univ).toReal
  have key := (P104.rep h (d := d') (f := f) hd H (by rw [hd']; simpa using hx) hx hne (z := (b, m - b)) rfl
    (by unfold S05.total; simp [m])).2 (fun e => F (e.1.1, e.2)) ?_
  · rw [nf, cfield_eq hx (-d.2)]
    exact key
  · intro e e' g h1 h2 hg hc hs ha hl
    refine hF (e.1.1, e.2) (e'.1.1, e'.2) g h1 h2 hg hc ?_ ha hl
    obtain ⟨s1, s2, -⟩ := P104.surf_field hs
    unfold rootSurface Srf.pull
    simp only
    rw [s1, s2]

open Classical in
/-- A function of the normal form, zero outside the good disks. -/
def test (γ : ℝ) (Ψ : S05.D → ℝ≥0∞) (d : S05.D) : ℝ≥0∞ := testF γ (fun c => Ψ (ofCanon γ c)) (dbl d)

theorem meas_test (h : γ ≠ 2) {Ψ : S05.D → ℝ≥0∞} (hΨ : Measurable Ψ) : Measurable (test γ Ψ) := by
  refine (P104.measurable_testF γ (hΨ.comp ?_)).comp meas_dbl
  exact ((P91.measurable_diskState h).comp (measurable_chg γ S06O2.conf_exp)).prodMk measurable_const

theorem test_inv (γ : ℝ) (Ψ : S05.D → ℝ≥0∞) : RootInvariant γ (test γ Ψ) := by
  intro d d' f h1 h2 hf hc hs ha hl
  refine P104.testF_inv γ _ (dbl d) (dbl d') f h1 h2 hf hc ?_ ha hl
  unfold rootSurface Srf.pull at hs
  injection hs with _ s2 s3
  have s4 := congrFun s3 0
  unfold markedSurface Srf.pull
  simp only [dbl] at s2 s4 ⊢
  rw [s2, s4]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem test_eq {Ψ : S05.D → ℝ≥0∞} {d : S05.D} (h : GoodD (dbl d)) : test γ Ψ d = Ψ (nf γ d) := by
  unfold test testF
  rw [ite_eq_left h, nf, cfield_eq h.1 d.2]
  rfl

theorem good_dbl (h : S04.Subcritical γ) {d : S05.D} {f : S04.StripField} (hd : d.1 = S04.diskState γ f)
    (H : P104.Fine γ (ofStrip γ f)) (hx : ‖d.2‖ = 1) : GoodD (dbl d) := by
  have ha : (d.1.2.1 : Measure ℂ) = P104.AM γ (ofStrip γ f) := by rw [hd]; exact P104.state_area h H
  exact ⟨hx, by show (d.1.2.1 : Measure ℂ) _ = 0; rw [ha]; exact P104.AM_ball _ _,
    by show (d.1.2.1 : Measure ℂ) ≠ 0; rw [ha]; exact P104.AM_ne H⟩

/-! ### The invariant set of good fields -/

/-- The invariant Borel set of good half-plane fields. -/
def fineSet (h : S04.Subcritical γ) : Set HField := (P104.exists_fine h).choose

theorem meas_fineSet (h : S04.Subcritical γ) : MeasurableSet (fineSet h) := (P104.exists_fine h).choose_spec.1
theorem fineSet_fine (h : S04.Subcritical γ) {k : HField} (hk : k ∈ fineSet h) : P104.Fine γ k := (P104.exists_fine h).choose_spec.2.1 k hk
theorem fineSet_moved (h : S04.Subcritical γ) (g : S04.DiskAut) {k : HField} (hk : k ∈ fineSet h) : moved γ g k ∈ fineSet h :=
  (P104.exists_fine h).choose_spec.2.2.1 g k hk
theorem fineSet_ae (h : S04.Subcritical γ) (s : ℝ) : ∀ᵐ ω ∂S04.shapeLaw γ, ofStrip γ (S04.diskField γ s ω) ∈ fineSet h :=
  (P104.exists_fine h).choose_spec.2.2.2 s

/-- The field of the disk is good. -/
def FineD (h : S04.Subcritical γ) (d : S05.D) : Prop := ofStrip γ d.1.1 ∈ fineSet h

theorem meas_FineD (h : S04.Subcritical γ) : MeasurableSet {d : S05.D | FineD h d} :=
  (P91.measurable_ofStrip γ).comp measurable_fst.fst (meas_fineSet h)

theorem ofStrip_unit (γ : ℝ) (d : S04.DiskState) : ofStrip γ d.1 = chg γ hWin S04.cayley (S05.unitField γ d) := by
  have e : S05.unitField γ d = chg γ dWin S04.uncayley (ofStrip γ d.1) :=
    (chg_comp γ S06P9.conf_log P88.conf_uncayley d.1).symm
  rw [e, chg_comp γ P88.conf_uncayley P88.conf_cayley]
  refine (chg_id γ _).symm.trans (S03S2.chg_congr' γ (fun w hw => ?_) _)
  exact (P88.uncayley_cayley (le_of_lt hw)).symm

theorem fine_inv (h : S04.Subcritical γ) {d d' : S05.D} {f : ℂ → ℂ} (hf : ConfOnto f dWin dWin)
    (hc : ContinuousOn f (Metric.closedBall 0 1)) (hs : S05.unitField γ d'.1 = chg γ dWin f (S05.unitField γ d.1)) :
    FineD h d ↔ FineD h d' := by
  obtain ⟨g, hg⟩ := P104.exists_aut hf hc
  have e : ofStrip γ d'.1.1 = moved γ g (ofStrip γ d.1.1) := by
    rw [ofStrip_unit, ofStrip_unit, hs]
    unfold moved
    rw [chg_comp γ hf.conf P88.conf_cayley, chg_comp γ P88.conf_cayley (P88.conf_act g)]
    refine S03S2.chg_congr' γ (fun w hw => ?_) _
    show f (S04.cayley w) = S04.cayley (act g w)
    rw [P88.cayley_act hw]
    exact hg (mem_closedBall_zero_iff.2 (P88.mem_disk.1 (P88.conf_cayley.maps hw)).le)
  unfold FineD
  rw [e]
  refine ⟨fun h1 => fineSet_moved h g h1, fun h1 => ?_⟩
  rw [← P104.moved_one (ofStrip γ d.1.1) g]
  exact fineSet_moved h _ h1

open Classical in
/-- Infinite at the disks which are not good. -/
def badTest (h : S04.Subcritical γ) (d : S05.D) : ℝ≥0∞ := if FineD h d then 0 else ⊤

theorem meas_badTest (h : S04.Subcritical γ) : Measurable (badTest h) := Measurable.ite (meas_FineD h) measurable_const measurable_const

theorem badTest_inv (h : S04.Subcritical γ) : RootInvariant γ (badTest h) := by
  intro d d' f _ _ hf hc hs _ _
  unfold rootSurface Srf.pull at hs
  injection hs with _ s2 _
  have e := fine_inv h hf hc s2
  unfold badTest
  by_cases h1 : FineD h d
  · rw [ite_eq_left h1, ite_eq_left (e.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt e.2 h1)]

end CriticalFK.P105
