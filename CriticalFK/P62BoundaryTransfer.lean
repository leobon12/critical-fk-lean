import CriticalFK.P62BoundaryExtraction

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32 MoT MoT.Anc MoT.S03A2 MoT.S03A1B

theorem disk_limit_exists {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2)
    (ht : Tendsto a atTop (𝓝 2))
    (H : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ, Limit univ a (S03F1.evenFld hWin h) μ)
    (z r : ℝ) : ∀ᵐ Z ∂S01.diskLaw z r,
      ∃ μ, Limit (edgeInterval z r) a (S03F1.evenFld (halfBallW z r) Z) μ := by
  obtain ⟨Z, hZ, hLaw, hs⟩ := plane_even_split z r
  have HH : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ,
      Limit (edgeInterval z r) a (S03F1.evenFld (halfBallW z r) (Z h)) μ := by
    filter_upwards [H, plane_edge ha, hs] with h ⟨μ, hμ⟩ hg ⟨w, hw, he⟩
    have hl := limit_restrict (half_le_plane z r) (S03A9A.flat_half z r) (subset_univ _) hμ hg
    have hgood : ∀ n, EdgeEvent (a n) (edgeInterval z r)
        (restrictField (halfBallW z r) (S03F1.evenFld hWin h)) :=
      fun n => (edge_loc (half_le_plane z r) (S03A9A.flat_half z r) (subset_univ _) (hg n)).1
    rw [S03A8.fld_cancel (hw.mono subset_union_left) he]
    exact ⟨_, limit_add (S03A9A.flat_half z r) (fun n => (ha n).2) ht hl hgood hw.neg⟩
  rw [← hLaw]
  exact (ae_map_iff hZ.aemeasurable
    ((exists_limit_measurable (S03A9A.flat_half z r) (fun n => (ha n).2)).preimage
      (S03F1.measurable_evenFld S03S2.ball_star (S03S2.half_le z r)))).2 HH

def Good {U : Window} (I : Set ℝ) (a : ℕ → ℝ) (h : Fld U) : Prop :=
  Limit I a h (selected I a h) ∧ ∀ n, EdgeEvent (a n) I h

theorem good_add {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {a : ℕ → ℝ} (ha : ∀ n, a n < 2) (ht : Tendsto a atTop (𝓝 2))
    {h : Fld U} (H : Good I a h) {w : ℂ → ℝ} (hw : ContinuousOn w (points U ∪ onLine I)) :
    Good I a (h + regular U w) := by
  have hl := limit_add hI ha ht H.1 H.2 hw
  exact ⟨by rwa [selected_eq hI.1 hl], fun n => (edge_weyl hI (H.2 n) hw).1⟩

theorem selected_add {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {a : ℕ → ℝ} (ha : ∀ n, a n < 2) (ht : Tendsto a atTop (𝓝 2))
    {h : Fld U} (H : Good I a h) {w : ℂ → ℝ} (hw : ContinuousOn w (points U ∪ onLine I)) :
    selected I a (h + regular U w) =
      (selected I a h).withDensity (fun x => ENNReal.ofReal (Real.exp (w x))) :=
  selected_eq hI.1 (limit_add hI ha ht H.1 H.2 hw)

theorem selected_restrict {U V : Window} (hVU : V ≤ U) {I J : Set ℝ}
    (hI : FlatEdge V I) (hIJ : I ⊆ J) {a : ℕ → ℝ} {h : Fld U} (H : Good J a h) :
    selected I a (restrictField V h) = (selected J a h).restrict I :=
  selected_eq hI.1 (limit_restrict hVU hI hIJ H.1 H.2)

theorem disk_good {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2)
    (ht : Tendsto a atTop (𝓝 2))
    (H : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ, Limit univ a (S03F1.evenFld hWin h) μ)
    (z r : ℝ) : ∀ᵐ Z ∂S01.diskLaw z r,
      Good (edgeInterval z r) a (S03F1.evenFld (halfBallW z r) Z) := by
  filter_upwards [disk_limit_exists ha ht H z r, disk_edge ha] with Z hZ hg
  exact ⟨selected_spec isOpen_Ioo hZ, hg⟩

theorem halfA_sub (z r : ℝ) : points (halfBallW z r) ∪ onLine (edgeInterval z r) ⊆ halfA z r := by
  rintro x (hx | ⟨t, ht, rfl⟩)
  · exact ⟨hx.1, le_of_lt (show 0 < x.im from hx.2)⟩
  · exact ⟨S03A9A.real_ball.2 ht, by simp⟩

theorem transfer_dom {z r : ℝ} {Q : Fld (halfBallW z r) → Prop}
    (hadd : ∀ h w, ContinuousOn w (points (halfBallW z r) ∪ onLine (edgeInterval z r)) → Q h →
      Q (h + regular (halfBallW z r) w))
    (hbase : ∀ᵐ Z ∂S01.diskLaw z r, Q (S03F1.evenFld (halfBallW z r) Z))
    {P : Measure (Fld (halfBallW z r))} (H : DomMixed z r P) : ∀ᵐ h ∂P, Q h := by
  have hcl : IsClosed {x : ℂ | 0 ≤ x.im} := isClosed_le continuous_const Complex.continuous_im
  haveI : LocallyCompactSpace (halfA z r) :=
    (Metric.isOpen_ball.isLocallyClosed.inter hcl.isLocallyClosed).locallyCompactSpace
  have hZ : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z r)),
      GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, Q (S03F1.evenFld (halfBallW z r) (Z ω)) := by
    intro Ω _ P Z hz
    have hz' := (S03S2.gff_iff_zb.1 hz).2
    have he : P.map Z = S01.diskLaw z r := Lib.N25_2.map_eq_gffLaw_zero
      (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hz'
    rw [← he] at hbase
    exact ae_of_ae_map hz'.measurable.aemeasurable hbase
  exact dom_event (D := ballW z r) (B := halfBallW z r) (Good := Q)
    (E := S03F1.evenFld (halfBallW z r)) (A := halfA z r) (Metric.isOpen_ball.measurableSet.inter hcl.measurableSet)
    (fun x hx => ⟨hx.1, le_of_lt (show 0 < x.im from hx.2)⟩) (halfA_closure z r)
    (S03F1.measurable_evenFld S03S2.ball_star (S03S2.half_le z r))
    (fun h w hw hh => hadd h w (hw.mono (halfA_sub z r)) hh) hZ H

theorem good_dom {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2)
    (ht : Tendsto a atTop (𝓝 2))
    (H : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ, Limit univ a (S03F1.evenFld hWin h) μ)
    {z r : ℝ} {P : Measure (Fld (halfBallW z r))} (hd : DomMixed z r P) :
    ∀ᵐ h ∂P, Good (edgeInterval z r) a h :=
  transfer_dom (Q := Good (edgeInterval z r) a) (fun h w hw hh => good_add (S03A9A.flat_half z r) (fun n => (ha n).2) ht hh hw)
    (disk_good ha ht H z r) hd

end CriticalFK.P62.Boundary
