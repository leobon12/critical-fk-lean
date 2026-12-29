import CriticalFK.P1918Fields
import CriticalFK.P1747Gen

/-! P1918: the read at the small place is one Borel reader (`fieldPart`, `smallTests`) of the fields on `wide` and of the profiles in
closedBall 10 (5t). The read at the place y is the same reader in the chart `wideChart t y`. `prob_eq`: the probability of an
event inside a wall is the integral of one function of `big`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1918
open S15 I01 P567 P1874 P705 MoT.S03S2
open P1914 (K4 Anti moved_anti moved_moved moved_near ordinary_regular patch toNear toNear_local toNear_measurable)

/-- The disk around the small place. -/
abbrev Kt (t : ℝ) : Set ℂ := Metric.closedBall 10 (5 * t)

/-! ### Profiles -/

def smallList (t : ℝ) (v : ℕ → ℝ≥0∞) (q : ℕ) : ℝ≥0∞ :=
  ⨆ (q' : ℕ) (_ : TestInto (10 - 10 * t) t (testCode (supportCoordinate K4 q)) (testCode q')) (_ : testSupport q' ⊆ Kt t), v q'

def smallTests (t : ℝ) (v : PassageProfiles) : PassageProfiles := (smallList t v.1, smallList t v.2)

theorem smallList_measurable (t : ℝ) : Measurable (smallList t) :=
  Measurable.of_eval fun _ => Measurable.iSup fun q' => Measurable.iSup fun _ => Measurable.iSup fun _ => measurable_pi_apply q'

theorem smallTests_measurable (t : ℝ) : Measurable (smallTests t) :=
  ((smallList_measurable t).comp measurable_fst).prodMk ((smallList_measurable t).comp measurable_snd)

theorem smallList_keep (t : ℝ) (v : ℕ → ℝ≥0∞) : smallList t (fun q => v (supportCoordinate (Kt t) q)) = smallList t v :=
  funext fun _ => iSup_congr fun q' => iSup_congr fun _ => iSup_congr fun h => congrArg v (supportCoordinate_exact _ q' h)

theorem smallList_eq {t : ℝ} (ht : 0 < t) {v : ℕ → ℝ≥0∞} (hv : Anti v) (q : ℕ) :
    smallList t v q = movedTest (10 - 10 * t) t v (supportCoordinate K4 q) := by
  refine (moved_near (O := Metric.ball 10 (5 * t)) (by exact_mod_cast ht.ne') hv (support_coordinate K4 q) Metric.isBounded_closedBall
    Metric.isOpen_ball (fun w hw => ?_) Metric.isClosed_closedBall Metric.ball_subset_closedBall).symm
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  rw [Metric.mem_ball, dist_eq_norm, show (10 - 10 * t + t * w - 10 : ℂ) = t * (w - 10) by ring, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht]
  nlinarith

theorem wide_mul {t : ℝ} (ht : 0 < t) (y : Place) : (wideChart t y).2 * t = y.2 :=
  div_mul_cancel₀ _ (by exact_mod_cast ht.ne')

theorem wide_add {t : ℝ} (ht : 0 < t) (y : Place) : (wideChart t y).1 + (wideChart t y).2 * (10 - 10 * t) = y.1 := by
  have h := wide_mul ht y
  simp only [wideChart] at h ⊢
  linear_combination (-10 : ℂ) * h

/-- The moved profiles in the chart `wideChart t y`, read at the small place, are the profiles at y. -/
theorem smallList_moved {t : ℝ} (ht : 0 < t) {y : Place} (hy : y.2 ≠ 0) (v : ℕ → ℝ≥0∞) (q : ℕ) :
    smallList t (movedTest (wideChart t y).1 (wideChart t y).2 v) q = movedTest y.1 y.2 v (supportCoordinate K4 q) := by
  rw [smallList_eq ht (moved_anti _ _ v), moved_moved (by exact_mod_cast ht.ne') (P1917.wide_ne ht hy), wide_add ht, wide_mul ht]

/-! ### Fields -/

theorem patch_le {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : patch (10 - 10 * t) t ≤ wide := by
  refine Metric.ball_subset_ball' ?_
  rw [show (10 - 10 * t + t * 10 : ℂ) = 10 by ring, dist_self, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  linarith

/-- The fields at the small place, from the fields on `wide`. -/
def fieldPart (t : ℝ) (l : Big) : LocalPair near :=
  toNear (10 - 10 * t) t (restrictField (patch (10 - 10 * t) t) l.1, S10.localField (patch (10 - 10 * t) t) l.2)

theorem fieldPart_measurable {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : Measurable (fieldPart t) :=
  (toNear_measurable (by exact_mod_cast ht.ne')).comp
    (((Lib.N2_3R.measurable_restrictField (patch_le ht h1)).comp measurable_fst).prodMk ((P203.measurable_localField _).comp measurable_snd))

theorem fieldPart_big {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) (F : FieldPair) :
    fieldPart t (big F) = S16.localFields near (zoomFields (10 - 10 * t) t 0 F) := by
  rw [← toNear_local (by exact_mod_cast ht.ne')]
  exact congrArg (fun p => toNear (10 - 10 * t) t (p, S10.localField (patch (10 - 10 * t) t) F.2))
    (Lib.N21_2.restrictField_trans (patch_le ht h1) le_top F.1)

theorem fieldPart_moved {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) {y : Place} (hy : y.2 ≠ 0) (F : FieldPair) :
    fieldPart t (big (zoomFields (wideChart t y).1 (wideChart t y).2 0 F)) = S16.localFields near (zoomFields y.1 y.2 0 F) := by
  rw [fieldPart_big ht h1, P1917.zoom_zoom _ _ (P1917.wide_ne ht hy) (by exact_mod_cast ht.ne'), wide_add ht, wide_mul ht]

/-- The pair on `wide`. -/
def onWide (l : Big) : LocalPair wide := (l.1, S10.localField wide l.2)

theorem onWide_measurable : Measurable onWide := measurable_fst.prodMk ((P203.measurable_localField _).comp measurable_snd)

/-! ### Walls -/

/-- A countable list of Borel walls which finds a whole wall whenever there is one. -/
theorem walls_list (hh : S10.U6_1h) {K : Set ℂ} (hK : IsCompact K) (U : Window) :
    ∃ (A : ℕ × Bool → Set S10.AuxiliaryField) (w : ℕ → S10.AuxiliaryField → S10.Wall), (∀ p, MeasurableSet (A p)) ∧ (∀ n, Measurable (w n)) ∧
      ∀ᵐ J ∂S10.auxiliaryLaw, ∀ h : PlaneField, (Enclosed K U (h,J) → ∃ p, J ∈ A p) ∧
        ∀ p, J ∈ A p → S16.WholeWallAround (h,J) K U (w p.1 J) p.2 := by
  obtain ⟨hm, -, hv⟩ := (hh false).1
  let sd : Bool → Side := fun b => if b then .left else .right
  refine ⟨fun p => S10.walls false ⁻¹' ({S | S p.1 ≠ none} ∩ {S | ∃ k, Around K U (S10.selectedWall S p.1) (sd p.2) k}),
    fun n J => S10.selectedWall (S10.walls false J) n, fun p => hm ?_, fun n => (P208.measurable_selectedWall n).comp hm, ?_⟩
  · refine ((measurable_pi_apply p.1 : Measurable (fun S : S10.WallSystem => S p.1))
      (IGBlueprint.Lib.N34_2.measurableSet_option_ne_none S10.Wall)).inter ?_
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun k => (P208.measurable_selectedWall p.1) (around_measurable hK U _ k)
  · filter_upwards [hv] with J hJ h
    refine ⟨?_, ?_⟩
    · rintro ⟨W, side, ⟨n, hn⟩, hW, h3⟩
      have hn' : S10.walls false J n = some W := hn
      refine ⟨(n,side), by simp [hn'], ?_⟩
      have := (around_iff hK U hW _).1 h3
      simpa [S10.selectedWall, hn'] using this
    · rintro ⟨n, side⟩ ⟨hn, hk⟩
      obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 hn
      have e : S10.selectedWall (S10.walls false J) n = W := by simp [S10.selectedWall, hW]
      have hocc : S10.Occurs (S10.walls false J) W := ⟨n, hW⟩
      have hval := (hJ.1 W hocc).1
      change ∃ k, Around K U (S10.selectedWall (S10.walls false J) n) (sd side) k at hk
      rw [e] at hk
      change S16.WholeWallAround (h,J) K U (S10.selectedWall (S10.walls false J) n) side
      rw [e]
      exact ⟨hocc, hval, (around_iff hK U hval (sd side)).2 hk⟩

/-! ### The probability of an event inside a wall -/

/-- The conditional probability, from the kernel Q and the list of walls. -/
def psi (t : ℝ) (E : Set NearRead) (A : ℕ × Bool → Set S10.AuxiliaryField) (w : ℕ → S10.AuxiliaryField → S10.Wall)
    (Q : Kernel (LocalPair wide × S10.Wall × Bool) PassageProfiles) (l : Big) : ℝ≥0∞ :=
  ⨆ p : ℕ × Bool, if l.2 ∈ A p then Q (onWide l, w p.1 l.2, p.2) {v | (fieldPart t l, smallTests t v) ∈ E} else 0

section
variable {t : ℝ} {E : Set NearRead} {A : ℕ × Bool → Set S10.AuxiliaryField} {w : ℕ → S10.AuxiliaryField → S10.Wall}
  {Q : Kernel (LocalPair wide × S10.Wall × Bool) PassageProfiles}

theorem read_set (ht : 0 < t) (h1 : t ≤ 1) (hE : MeasurableSet E) :
    MeasurableSet {q : Big × PassageProfiles | (fieldPart t q.1, smallTests t q.2) ∈ E} :=
  (((fieldPart_measurable ht h1).comp measurable_fst).prodMk ((smallTests_measurable t).comp measurable_snd)) hE

theorem psi_measurable (ht : 0 < t) (h1 : t ≤ 1) (hE : MeasurableSet E) (hA : ∀ p, MeasurableSet (A p)) (hw : ∀ n, Measurable (w n))
    [IsMarkovKernel Q] : Measurable (psi t E A w Q) := by
  refine Measurable.iSup fun p => Measurable.ite (measurable_snd (hA p)) ?_ measurable_const
  have mg : Measurable fun l : Big => (onWide l, w p.1 l.2, p.2) :=
    onWide_measurable.prodMk (((hw p.1).comp measurable_snd).prodMk measurable_const)
  exact Kernel.measurable_kernel_prodMk_left (κ := Q.comap _ mg) (read_set ht h1 hE)

theorem psi_le [IsMarkovKernel Q] (l : Big) : psi t E A w Q l ≤ 1 :=
  iSup_le fun p => by split_ifs; exacts [prob_le_one, zero_le]

theorem prob_eq (ht : 0 < t) (h1 : t ≤ 1) (hE : MeasurableSet E) (hA : ∀ p, MeasurableSet (A p)) (hw : ∀ n, Measurable (w n))
    [IsMarkovKernel Q] (hl : ∀ᵐ J ∂S10.auxiliaryLaw, ∀ h : PlaneField, (Enclosed (Kt t) wide (h,J) → ∃ p, J ∈ A p) ∧
        ∀ p, J ∈ A p → S16.WholeWallAround (h,J) (Kt t) wide (w p.1 J) p.2)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → FieldPair} (hF : Measurable F) {X : Ω → PassageProfiles}
    (hX : Measurable X) {G : FieldPair → FieldPair} (hG : Measurable G) (hac : (μ.map F).map (fun f => (G f).2) ≪ S10.auxiliaryLaw)
    (hQ : ∀ᵐ ω ∂μ, ∀ wall side, S16.WholeWallAround (G (F ω)) (Kt t) wide wall side →
      condDistrib X F μ (F ω) = Q (S16.localFields wide (G (F ω)),wall,side)) :
    μ {ω | (fieldPart t (big (G (F ω))), smallTests t (X ω)) ∈ E ∧ Enclosed (Kt t) wide (G (F ω))} =
      ∫⁻ l, psi t E A w Q l ∂(μ.map F).map fun f => big (G f) := by
  have mg : Measurable fun f => big (G f) := big_measurable.comp hG
  have hl' : ∀ᵐ ω ∂μ, (Enclosed (Kt t) wide (G (F ω)) → ∃ p, (G (F ω)).2 ∈ A p) ∧
      ∀ p, (G (F ω)).2 ∈ A p → S16.WholeWallAround (G (F ω)) (Kt t) wide (w p.1 (G (F ω)).2) p.2 :=
    (ae_of_ae_map hF.aemeasurable (ae_of_ae_map hG.snd.aemeasurable (hac.ae_le hl))).mono fun ω h => h (G (F ω)).1
  set D : Set (Big × PassageProfiles) := {q | (fieldPart t q.1, smallTests t q.2) ∈ E} ∩ {q | q.1.2 ∈ ⋃ p, A p}
  have hD : MeasurableSet D := (read_set ht h1 hE).inter (measurable_fst.snd (MeasurableSet.iUnion hA))
  have h2 := P1747.prob_section (P := μ) hF hX mg hD MeasurableSet.univ
  rw [preimage_univ, univ_inter, Measure.restrict_univ] at h2
  have mk : Measurable fun f => condDistrib X F μ f {v | (big (G f),v) ∈ D} :=
    Kernel.measurable_kernel_prodMk_left (κ := condDistrib X F μ) ((mg.comp measurable_fst).prodMk measurable_snd hD)
  rw [lintegral_map mk hF] at h2
  have mp : Measurable fun f => psi t E A w Q (big (G f)) := (psi_measurable ht h1 hE hA hw).comp mg
  rw [lintegral_map (psi_measurable ht h1 hE hA hw) mg, lintegral_map mp hF]
  refine (measure_congr ?_).trans (h2.trans (lintegral_congr_ae ?_))
  · filter_upwards [hl'] with ω hω
    refine propext (and_congr Iff.rfl ⟨fun h => mem_iUnion.2 (hω.1 h), fun h => ?_⟩)
    obtain ⟨p, hp⟩ := mem_iUnion.1 h
    exact ⟨_, _, hω.2 p hp⟩
  · filter_upwards [hl', hQ] with ω hω hq
    have key : ∀ p, (G (F ω)).2 ∈ A p → Q (onWide (big (G (F ω))), w p.1 (G (F ω)).2, p.2)
        {v | (fieldPart t (big (G (F ω))), smallTests t v) ∈ E} = condDistrib X F μ (F ω) {v | (big (G (F ω)),v) ∈ D} := fun p hp => by
      rw [hq _ _ (hω.2 p hp)]
      refine congrArg _ (Set.ext fun v => ⟨fun h => ⟨h, mem_iUnion.2 ⟨p, hp⟩⟩, fun h => h.1⟩)
    by_cases h : ∃ p, (G (F ω)).2 ∈ A p
    · obtain ⟨p, hp⟩ := h
      refine le_antisymm (le_iSup_of_le p ?_) (iSup_le fun p' => ?_)
      · rw [ite_eq_left (show (big (G (F ω))).2 ∈ A p from hp)]; exact (key p hp).ge
      · by_cases hp' : (big (G (F ω))).2 ∈ A p'
        · rw [ite_eq_left hp']; exact (key p' hp').le
        · rw [ite_eq_right hp']; exact zero_le
    · have e : {v | (big (G (F ω)),v) ∈ D} = ∅ := eq_empty_of_forall_notMem fun v hv => h (mem_iUnion.1 hv.2)
      rw [e, measure_empty]
      refine (le_antisymm (iSup_le fun p => ?_) zero_le).symm
      rw [ite_eq_right (show (big (G (F ω))).2 ∉ A p from fun hp => h ⟨p, hp⟩)]

end
end CriticalFK.P1918
#print axioms CriticalFK.P1918.prob_eq
