import CriticalFK.P626Weyl
import CriticalFK.P613Orientation
import CriticalFK.P612InnerRotation

/-! P723 (2): a field on the punctured disk which is good for two opposite cuts of the
circle is good in every collar of the circle, also at the cut. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical Real

namespace CriticalFK.P723
open S49 P603 P626

/-- Goodness is local: it may be tested on a countable cover by flat pieces. -/
theorem cg_cover {U : Window} {I : Set ℝ} (hI : FlatEdge U I) {W : ℕ → Window} {J : ℕ → Set ℝ}
    (hW : ∀ i, W i ≤ U) (hJ : ∀ i, FlatEdge (W i) (J i)) (hc : I ⊆ ⋃ i, J i) {h : Fld U}
    (H : ∀ i, P291.CG (J i) (restrictField (W i) h)) : P291.CG I h := by
  have hE n : S03A1B.EdgeEvent (P291.sq n) I h :=
    S03A2.edge_glue hI hW hJ hc fun i => (H i).event n
  refine ⟨fun n => ⟨(hE n).lim, (hE n).bands, fun x hx => ?_⟩, _,
    P62.Boundary.glue_limits hI.1 hW hJ hc (fun n => (P291.sq_mem n).2) hE
      (fun i n => (H i).event n) fun i => (H i).spec (hJ i).1⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
  obtain ⟨r, hr, hrW, ht⟩ := ((H i).good n).test x hi
  refine ⟨r, hr, hrW.trans (hW i), ?_⟩
  rwa [S03S2.rest_rest hrW (hW i)] at ht

variable {s : ℝ} {χ : ℂ → ℂ} {ρ : ℂ}

/-- The collar map seen from the angle strip, turned by `ρ`. -/
def turned (χ : ℂ → ℂ) (ρ z : ℂ) : ℂ := χ (E z) / ρ

theorem turned_cont (H : P613.Collar s χ) :
    ContinuousOn (turned χ ρ) (points (slab s) ∪ {z | z.im = 0}) := by
  refine ((H.cont.comp continuous_E.continuousOn ?_)).div_const _
  rintro z (hz | hz)
  · exact Or.inl (P625.points_ring s ▸ (P625.conf_angle s).maps hz)
  · refine Or.inr ?_
    change ‖E z‖ = 1
    rw [norm_E, show z.im = 0 from hz]; simp

theorem turned_norm (H : P613.Collar s χ) (hρ : ‖ρ‖ = 1) (x : ℝ) : ‖turned χ ρ x‖ = 1 := by
  rw [turned, norm_div, hρ, div_one]
  exact H.edge (norm_Er x)

theorem turned_in (H : P613.Collar s χ) (hρ : ‖ρ‖ = 1) {z : ℂ} (hz : z ∈ points (slab s)) :
    0 < ‖turned χ ρ z‖ ∧ ‖turned χ ρ z‖ < 1 := by
  rw [turned, norm_div, hρ, div_one]
  exact H.maps (P625.points_ring s ▸ (P625.conf_angle s).maps hz)

theorem slit_of_circle {u : ℂ} (h1 : ‖u‖ = 1) (hn : u ≠ -1) : u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun ha => hn ?_, norm_ne_zero_iff.1 (by rw [h1]; norm_num)⟩
  have h := Complex.norm_mul_exp_arg_mul_I u
  rw [h1, ha, Complex.exp_pi_mul_I] at h
  simpa using h.symm

theorem isOpen_piece (H : P613.Collar s χ) (ρ : ℂ) :
    IsOpen (points (slab s) ∩ turned χ ρ ⁻¹' Complex.slitPlane) :=
  ((turned_cont H).mono subset_union_left).isOpen_inter_preimage (slab s).isOpen
    Complex.isOpen_slitPlane

/-- The part of the strip on which the turned collar map has a logarithm. -/
def pieceW (H : P613.Collar s χ) (ρ : ℂ) : Window :=
  ⟨points (slab s) ∩ turned χ ρ ⁻¹' Complex.slitPlane, isOpen_piece H ρ⟩

def pieceJ (χ : ℂ → ℂ) (ρ : ℂ) : Set ℝ := {x | x ∈ Jc ∧ turned χ ρ x ≠ -1}

def logChart (χ : ℂ → ℂ) (ρ z : ℂ) : ℂ := -Complex.I * Complex.log (turned χ ρ z)
def logEdge (χ : ℂ → ℂ) (ρ : ℂ) (x : ℝ) : ℝ := (turned χ ρ x).arg

theorem turned_real (H : P613.Collar s χ) : Continuous fun x : ℝ => turned χ ρ x :=
  continuousOn_univ.1 (((turned_cont H).mono subset_union_right).comp
    Complex.continuous_ofReal.continuousOn fun x _ => Complex.ofReal_im x)

theorem piece_open (H : P613.Collar s χ) : IsOpen (pieceJ χ ρ) :=
  isOpen_Ioo.inter (isOpen_ne_fun (turned_real H) continuous_const)

theorem piece_flat (H : P613.Collar s χ) (hρ : ‖ρ‖ = 1) :
    FlatEdge (pieceW H ρ) (pieceJ χ ρ) := by
  refine ⟨piece_open H, fun x hx => ?_⟩
  obtain ⟨r, hr, he⟩ := (P625.flat_slab H.radius.2).2 x hx.1
  have hc := (turned_cont (ρ := ρ) H).continuousWithinAt (x := (x : ℂ)) (Or.inr (Complex.ofReal_im x))
  have hn := hc.preimage_mem_nhdsWithin
    (Complex.isOpen_slitPlane.mem_nhds (slit_of_circle (turned_norm H hρ x) hx.2))
  obtain ⟨t, ht, hb⟩ := Metric.mem_nhdsWithin_iff.1 hn
  refine ⟨min r t, lt_min hr ht, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzb⟩
    exact ⟨hzb, (he.subset ⟨hz.1, Metric.ball_subset_ball (min_le_left _ _) hzb⟩).2⟩
  · rintro ⟨hzb, hz⟩
    have hs := (he.symm.subset ⟨Metric.ball_subset_ball (min_le_left _ _) hzb, hz⟩).1
    exact ⟨⟨hs, hb ⟨Metric.ball_subset_ball (min_le_right _ _) hzb, Or.inl hs⟩⟩, hzb⟩

theorem E_log {u : ℂ} (hu : u ≠ 0) : E (-Complex.I * Complex.log u) = u := by
  unfold E
  rw [show Complex.I * (-Complex.I * Complex.log u) = -(Complex.I * Complex.I) * Complex.log u by ring,
    Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log hu]

theorem E_logChart (H : P613.Collar s χ) (hρ : ‖ρ‖ = 1) {z : ℂ} (hz : z ∈ points (slab s)) :
    ρ * E (logChart χ ρ z) = χ (E z) := by
  rw [logChart, E_log (norm_pos_iff.1 (turned_in H hρ hz).1), turned,
    mul_div_cancel₀ _ (norm_ne_zero_iff.1 (by rw [hρ]; norm_num))]

theorem piece_chart (H : P613.Collar s χ) (hρ : ‖ρ‖ = 1) :
    EdgeChart (logChart χ ρ) (pieceW H ρ) (slab 0) (pieceJ χ ρ) Jc (logEdge χ ρ) := by
  have hsub : points (pieceW H ρ) ⊆ points (slab s) := fun z hz => hz.1
  refine ⟨⟨?_, ?_, ?_⟩, piece_flat H hρ, fun x hx => ⟨?_, ?_⟩⟩
  · have hd : DifferentiableOn ℂ (turned χ ρ) (points (pieceW H ρ)) := by
      refine ((H.hol.comp (P625.conf_angle s).diff ?_).div_const ρ).mono hsub
      intro z hz
      exact P625.points_ring s ▸ (P625.conf_angle s).maps hz
    exact (hd.clog fun z hz => hz.2).const_mul _
  · intro z hz w hw he
    have h1 : χ (E z) = χ (E w) := by
      rw [← E_logChart H hρ hz.1, ← E_logChart H hρ hw.1]; exact congrArg (fun v => ρ * E v) he
    have mz := (P625.conf_angle s).maps hz.1
    have mw := (P625.conf_angle s).maps hw.1
    rw [P625.points_ring] at mz mw
    exact (P625.conf_angle s).inj hz.1 hw.1 (H.inj (Or.inl mz) (Or.inl mw) h1)
  · intro z hz
    have hn := turned_in H hρ hz.1
    have ha := (Complex.mem_slitPlane_iff_arg.1 hz.2).1
    rw [mem_slab]
    constructor
    · have : (logChart χ ρ z).im = -Real.log ‖turned χ ρ z‖ := by simp [logChart, Complex.log_re]
      rw [this]
      exact neg_pos.2 (Real.log_neg hn.1 hn.2)
    · have : (logChart χ ρ z).re = (turned χ ρ z).arg := by simp [logChart, Complex.log_im]
      rw [this]
      exact abs_lt.2 ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) ha⟩
  · have ha := (Complex.mem_slitPlane_iff_arg.1 (slit_of_circle (turned_norm H hρ x) hx.2)).1
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) ha⟩
  · have he : logChart χ ρ x = (logEdge χ ρ x : ℂ) := by
      apply Complex.ext
      · simp [logChart, logEdge, Complex.log_im]
      · simp [logChart, Complex.log_re, turned_norm H hρ x]
    rw [← he]
    have hc := ((turned_cont (ρ := ρ) H).continuousWithinAt (x := (x : ℂ))
      (Or.inr (Complex.ofReal_im x))).mono
        (show points (pieceW H ρ) ⊆ points (slab s) ∪ {z | z.im = 0} from fun z hz => Or.inl hz.1)
    exact ((hc.clog (slit_of_circle (turned_norm H hρ x) hx.2)).const_mul _).tendsto

/-- The field in the collar, in the strip. -/
def stripF (s : ℝ) (χ : ℂ → ℂ) (k : PField) : Fld (slab s) :=
  chg 2 (slab s) E (chg 2 (ringWin s) χ k)

theorem collar_conf (H : P613.Collar s χ) : Conf χ (ringWin s) pWin := by
  constructor <;> rw [P625.points_ring]
  · exact H.hol
  · exact H.inj.mono subset_union_left
  · rw [P625.points_ring]; exact H.maps

theorem piece_field (H : P613.Collar s χ) (hρ : ‖ρ‖ = 1) (k : PField) :
    chg 2 (pieceW H ρ) (logChart χ ρ) (slabF 2 (chg 2 pWin (fun z => ρ * z) k)) =
      restrictField (pieceW H ρ) (stripF s χ k) := by
  have hsub : pieceW H ρ ≤ slab s := fun z hz => hz.1
  have hr := P612.rotation_conf hρ
  have hL := (piece_chart H hρ).1
  rw [slabF, chg_comp 2 hr conf_E, chg_comp 2 (hr.comp conf_E) hL, stripF,
    chg_comp 2 (collar_conf H) (P625.conf_angle s),
    S03S2.rest_chg 2 ((collar_conf H).comp (P625.conf_angle s)) hsub]
  exact S03S2.chg_congr' 2 (fun z (hz : z ∈ points (pieceW H ρ)) => E_logChart H hρ hz.1) k

/-- Two opposite cuts suffice for goodness in the whole collar. -/
theorem collar_good (H : P613.Collar s χ) {k : PField}
    (h1 : BoundaryGood (chg 2 pWin (fun z => (1 : ℂ) * z) k))
    (h2 : BoundaryGood (chg 2 pWin (fun z => (-1 : ℂ) * z) k)) :
    BoundaryGood (chg 2 (ringWin s) χ k) := by
  let σ : ℕ → ℂ := fun n => if n = 0 then 1 else -1
  have hσ n : ‖σ n‖ = 1 := by dsimp only [σ]; split_ifs <;> simp
  have hg n : BoundaryGood (chg 2 pWin (fun z => σ n * z) k) := by
    by_cases hn : n = 0
    · simpa only [σ, hn, ite_true] using h1
    · simpa only [σ, hn, ite_false] using h2
  refine cg_cover (h := stripF s χ k) (P625.flat_slab H.radius.2)
    (W := fun n => pieceW H (σ n)) (J := fun n => pieceJ χ (σ n))
    (fun n => show pieceW H (σ n) ≤ slab s from fun z hz => hz.1) (fun n => piece_flat H (hσ n)) (fun x hx => ?_) fun n => ?_
  · rw [mem_iUnion]
    by_cases h : turned χ 1 x = -1
    · refine ⟨1, hx, ?_⟩
      have : turned χ (-1) x = 1 := by
        unfold turned at h ⊢
        rw [div_one] at h
        rw [h]; norm_num
      simp only [σ, one_ne_zero, ite_false, this]
      norm_num
    · exact ⟨0, hx, by simpa only [σ, ite_true] using h⟩
  · rw [← piece_field H (hσ n)]
    exact (P291.cg_chart P603.flat_J (hg n) (piece_chart H (hσ n))).1

end CriticalFK.P723
#print axioms CriticalFK.P723.collar_good
