import CriticalFK.P466Read
import CriticalFK.P466Match
import CriticalFK.P201Core
import CriticalFK.P201Good
import CriticalFK.P213Field
import CriticalFK.S10Checks
import InteractingSLE.WangWu.BridgeTrace

/-!
# Good samples

`Hs h g`: what holds for almost every field `h` of the half-plane and `g = crit h`. The explored set has area zero and is connected with the outside
(these two proofs follow `P465Null`, which belongs to another task).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem ptsD : points dWin = IGBlueprint.D := S10.points_dWin

theorem toHalf_bij : IsConformalBijection toHalf (points dWin) (points hWin) :=
  ⟨toHalf_conf'.diff, toHalf_conf'.maps, toHalf_conf'.inj, fun z hz => by
    have hz' : 0 < z.im := hz
    have h1 : z + 2 * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    refine ⟨(z - 2 * Complex.I) / (z + 2 * Complex.I), ?_, toHalf_inv h1⟩
    show _ ∈ points dWin
    rw [ptsD]
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 h1)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith⟩

theorem loop_law' : zeroLaw.map (pullAdd dWin toHalf (fun _ => 0)) = gffLaw dWin (fun _ => 0) :=
  P213.map_pullAdd_zero toHalf_bij IGBlueprint.Lib.N7_1F.hWin_adm

/-- The area of the loop layer. -/
theorem loops_null' (h1 : P201.TV) : ∀ᵐ h ∂zeroLaw, volume ((loopLayer h).trace ∩ IGBlueprint.D) = 0 := by
  have hg := P201.gap_pos
  have h2 := P201.tv_rev round_isJordanWindow.2
    (h1.2 dWin round_isDirichletDomain 0 (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)).1
  have hr := h2.reg
  rw [← loop_law'] at hr
  have hm : Measurable (pullAdd dWin toHalf (fun _ => 0) : HField → Fld dWin) :=
    P213.measurable_pullAdd toHalf_bij.1 toHalf_bij.2.injOn toHalf_bij.2.mapsTo continuousOn_const
  filter_upwards [ae_of_ae_map hm.aemeasurable hr] with h h3
  rw [← ptsD]
  exact h3.2.2.1

/-- A good sample of the half-plane. -/
structure Hs (h : HField) (g : S05.Geometry) : Prop where
  tour : IsTour h g
  area : volume ((loopLayer h).trace ∩ IGBlueprint.D) = 0
  thin : volume (H ∩ (S44.line h).finiteTrace) = 0
  simple : (line h).Simple
  chord : halfChord (line h)
  fin : (line h).finish = pole
  cont : Continuous (trunkAt h)
  inj : Function.Injective (trunkAt h)
  zero : trunkAt h 0 = 0
  im0 : ∀ u, 0 ≤ (trunkAt h u).im
  far : Tendsto (fun u => pt (trunkAt h u)) atTop (𝓝 pole)
  thinR : interior {u | (trunkAt h u).im = 0} = ∅
  inD : ∀ n, CellIndex dWin (loopLayer h) n → closure (points (cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D
  disj : ∀ n m, CellIndex dWin (loopLayer h) n → CellIndex dWin (loopLayer h) m → n ≠ m →
    Disjoint (closure (points (cell dWin (loopLayer h) n))) (closure (points (cell dWin (loopLayer h) m)))
  thinL : ∀ n, CellIndex dWin (loopLayer h) n → interior {u | trunkAt h u ∈ ring h n} = ∅

theorem ae_hs (h1 : P201.TV) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops) (h5 : Q13_meet) :
    ∀ᵐ h ∂zeroLaw, Hs h (crit h) := by
  filter_upwards [(crit_spec h2).2.2, loops_null' h1, h3.2.2.2, h4.2, h5] with h a b c d e
  refine ⟨a, b, ?_, c.1.1, c.1.2.1, c.1.2.1.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2,
    fun n hn => (d.2.1 n hn).2.2, d.2.2.1, e.2.2⟩
  refine InteractingSLE.volume_eq_zero_of_dimH_lt_two (c.1.2.2.1.2.trans ?_)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

variable {h : HField} {g : S05.Geometry}

/-- The closed filling. -/
theorem fill_half {n : ℕ} (hn : closure (points (cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D) :
    IsOpen (filling h n) ∧ closure (filling h n) = toHalf '' closure (points (cell dWin (loopLayer h) n)) := by
  have hK : IsCompact (closure (points (cell dWin (loopLayer h) n))) :=
    ((Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (subset_closure.trans hn)).isCompact_closure
  rw [← ptsD] at hn
  have d2 := toHalf_conf'.diff.mono hn
  exact ⟨(IGBlueprint.Lib.N4_1.imgWin _ _ (toHalf_conf'.diff.mono (subset_closure.trans hn)) (toHalf_conf'.inj.mono (subset_closure.trans hn))).isOpen,
    (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn d2.continuousOn).isClosed).antisymm d2.continuousOn.image_closure⟩

theorem Hs.tame (G : Hs h g) : P103.Tame g := G.tour.full

theorem Hs.sam {c : ℝ} {x y : ℂ} {J : Fld dWin} (hd : GoodMarks x y) (G : Hs (chordField c x y J) (crit (chordField c x y J))) :
    Sam' c x y J (geo c x y J) := by
  have e : geo c x y J = crit (chordField c x y J) := geometry_eq _ _ _ _ hd
  rw [← e] at G
  exact { hd := hd, tour := G.tour, cont := G.cont, inj := G.inj, zero := G.zero, im0 := G.im0, thinR := G.thinR, inD := G.inD, disj := G.disj,
          thinL := G.thinL, simple := G.simple, chord := G.chord, far := G.far }

/-- The boundary of a cell is in the closed set of the layer. -/
theorem cell_front {A : Layer} {n : ℕ} {w : ℂ} (hw : w ∈ closure (points (cell dWin A n))) (hD : w ∈ IGBlueprint.D)
    (hn : w ∉ points (cell dWin A n)) : w ∈ A.trace := by
  by_contra hA
  have h1 : w ∈ P201.off dWin A := ⟨by rw [ptsD]; exact hD, hA⟩
  have h2 := P201.mem_cel_ix h1
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hw _ (P201.cel (P201.off dWin A) (P201.ix (P201.off dWin A) w)).isOpen h2
  have h3 := P201.mem_cell.1 hv2
  have e : P201.ix (P201.off dWin A) w = n := (P201.mem_cel.1 hv1).2.1.symm.trans (P201.mem_cel.1 h3).2.1
  rw [e] at h2
  exact hn (P201.mem_cell.2 h2)

/-- Where the full path is. -/
theorem Hs.where_full (G : Hs h g) (t : ℝ≥0) (hp : 0 < (g.full t).im) :
    g.full t ∈ (H ∩ (S44.line h).finiteTrace) ∪ toHalf '' ((loopLayer h).trace ∩ IGBlueprint.D) := by
  by_cases ht : InTour g t
  · right
    obtain ⟨j, a, b, hj, hI⟩ := ht
    obtain ⟨n, hn, T⟩ := G.tour.tours j a b hj
    have h1 : g.full t ∈ ring h n := T.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hI)
    have h2 : g.full t ∈ closure (filling h n) := frontier_subset_closure h1
    have ho : IsOpen (filling h n) := (fill_half (G.inD n hn.1)).1
    rw [(fill_half (G.inD n hn.1)).2] at h2
    obtain ⟨w, hw, e⟩ := h2
    have hD := G.inD n hn.1 hw
    refine ⟨w, ⟨cell_front hw hD fun hc => ?_, hD⟩, e⟩
    exact h1.2 (by rw [ho.interior_eq]; exact ⟨w, hc, e⟩)
  · left
    refine ⟨hp, ?_⟩
    rw [(G.tour.off t ht).1, G.tour.trunk]
    show pt _ ∈ (S44.line h).trace
    have hN := G
    have hu : (0 : ℝ) ≤ g.clock t := (g.clock t).2
    have h1 : (g.clock t : ℝ) / (1 + g.clock t) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h0 : 0 ≤ (g.clock t : ℝ) / (1 + g.clock t) := by positivity
    refine ⟨_, ⟨h0, h1.le⟩, ?_⟩
    have hne : (S44.line h).run ((g.clock t : ℝ) / (1 + g.clock t)) ≠ pole := by
      rw [← hN.fin]
      exact fun e => h1.ne (hN.simple ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ e)
    unfold trunkAt
    induction hx : (S44.line h).run ((g.clock t : ℝ) / (1 + g.clock t)) using OnePoint.rec with
    | infty => exact absurd hx hne
    | coe x => rfl

variable {x y : ℂ}

theorem marks (hd : GoodMarks x y) : P112.Marks (S07.geometricMarks x y) := hd

theorem trace_mo (hd : GoodMarks x y) (hg : P103.Tame g) (s : ℝ≥0) :
    S05.parentTrace (S07.geometricMarks x y) g s = P110.Mo x (P101.mid x y) (g.full s) := P112.trace_eq (marks hd) hg s

/-- A point of the disk on the path comes from the open half-plane. -/
theorem im_pos (hd : GoodMarks x y) (hg : P103.Tame g) {s : ℝ≥0}
    (hs : S05.parentTrace (S07.geometricMarks x y) g s ∈ IGBlueprint.D) : 0 < (g.full s).im := by
  refine lt_of_le_of_ne (hg.2 s) fun e => ?_
  have h1 := P110.mo_real hd.1 (P101.mid_norm x y) (P101.mid_im hd.1 hd.2.1 hd.2.2) e.symm
  rw [trace_mo hd hg] at hs
  exact (mem_ball_zero_iff.1 hs).ne h1

/-- **The path has area zero.** -/
theorem Hs.path_null (G : Hs h g) (hd : GoodMarks x y) :
    volume (range (S05.parentTrace (S07.geometricMarks x y) g) ∩ IGBlueprint.D) = 0 := by
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  set N : Set ℂ := (H ∩ (S44.line h).finiteTrace) ∪ toHalf '' ((loopLayer h).trace ∩ IGBlueprint.D) with hN
  have h0 : volume N = 0 := by
    refine measure_union_null G.thin ?_
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_ G.area
    exact (toHalf_bij.1.mono (by rw [ptsD]; exact inter_subset_right)).restrictScalars ℝ
  have h1 : volume (P110.Mo x (P101.mid x y) '' (N ∩ {z | 0 ≤ z.im})) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_ (measure_mono_null inter_subset_left h0)
    exact fun z hz => ((P110.mo_cont hm hz.2).restrictScalars ℝ).differentiableWithinAt
  refine measure_mono_null ?_ h1
  rintro _ ⟨⟨s, rfl⟩, hs⟩
  have h2 := im_pos hd G.tame hs
  exact ⟨g.full s, ⟨G.where_full s h2, h2.le⟩, (trace_mo hd G.tame s).symm⟩

theorem compl_conn : IsConnected (IGBlueprint.Dᶜ) := by
  have e : IGBlueprint.Dᶜ = (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) '' (Metric.sphere (0 : ℂ) 1 ×ˢ Ici (1 : ℝ)) := by
    ext z
    constructor
    · intro hz
      have h1 : 1 ≤ ‖z‖ := not_lt.1 fun h => hz (mem_ball_zero_iff.2 h)
      have h2 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      refine ⟨(z / (‖z‖ : ℝ), ‖z‖), ⟨?_, h1⟩, mul_div_cancel₀ _ h2⟩
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
    · rintro ⟨⟨w, r⟩, ⟨h1, h2⟩, rfl⟩ h
      have h3 := mem_ball_zero_iff.1 h
      rw [norm_mul, mem_sphere_zero_iff_norm.1 h1, mul_one, Complex.norm_real] at h3
      exact absurd (h3.trans_le (show (1 : ℝ) ≤ r from h2)) (not_lt.2 (le_abs_self r))
  rw [e]
  refine IsConnected.image ?_ _ (by fun_prop)
  refine (isConnected_sphere (by simp) _ zero_le_one).prod isConnected_Ici

/-- **The explored set is regular.** -/
theorem Hs.reg (G : Hs h g) (hd : GoodMarks x y) (t : ℝ≥0) {A : Layer}
    (hA : A.trace = closure (frontier IGBlueprint.D ∪ S05.parentTrace (S07.geometricMarks x y) g '' Icc 0 t)) :
    P201.Reg dWin A := by
  have key : frontier IGBlueprint.D ⊆ A.trace ∧ A.trace ⊆ closure IGBlueprint.D ∧
      volume (A.trace ∩ IGBlueprint.D) = 0 ∧ IsConnected (A.trace ∪ IGBlueprint.Dᶜ) := by
    set β := S05.parentTrace (S07.geometricMarks x y) g with hβ
    have hc : Continuous β := P103.parentTrace_continuous _ G.tame
    have hcl : IsClosed (frontier IGBlueprint.D ∪ β '' Icc 0 t) := isClosed_frontier.union (isCompact_Icc.image hc).isClosed
    have hA' : A.trace = frontier IGBlueprint.D ∪ β '' Icc 0 t := hA.trans hcl.closure_eq
    have h0 : g.full 0 = 0 := G.tour.trace.1
    have hz : ‖β 0‖ = 1 := P112.trace_zero (marks hd) G.tame h0
    have hfr : frontier (IGBlueprint.D) = Metric.sphere 0 1 := frontier_ball (0 : ℂ) one_ne_zero
    have hcD : closure (IGBlueprint.D) = Metric.closedBall 0 1 := closure_ball (0 : ℂ) one_ne_zero
    have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
    have hin : ∀ s, β s ∈ Metric.closedBall (0 : ℂ) 1 := fun s => by
      rw [mem_closedBall_zero_iff, hβ, trace_mo hd G.tame]
      rcases (G.tame.2 s).lt_or_eq with k | k
      · exact (P110.mo_lt hd.1 (P101.mid_norm x y) hm k).le
      · exact (P110.mo_real hd.1 (P101.mid_norm x y) hm k.symm).le
    refine ⟨by rw [hA']; exact subset_union_left, ?_, ?_, ?_⟩
    · rw [hA', hcD]
      refine union_subset (hfr.le.trans Metric.sphere_subset_closedBall) ?_
      rintro _ ⟨s, -, rfl⟩; exact hin s
    · refine measure_mono_null ?_ (G.path_null hd)
      rw [hA']
      rintro z ⟨h1 | ⟨s, -, rfl⟩, h2⟩
      · exact absurd h2 (by
          rw [hfr] at h1
          exact fun h => (mem_ball_zero_iff.1 h).ne (mem_sphere_zero_iff_norm.1 h1))
      · exact ⟨mem_range_self s, h2⟩
    · have hco : IsConnected (IGBlueprint.Dᶜ) := compl_conn
      have e : A.trace ∪ IGBlueprint.Dᶜ = IGBlueprint.Dᶜ ∪ β '' Icc 0 t := by
        have h3 : frontier IGBlueprint.D ⊆ IGBlueprint.Dᶜ := fun z h1 h2 => by
          rw [hfr] at h1
          exact (mem_ball_zero_iff.1 h2).ne (mem_sphere_zero_iff_norm.1 h1)
        rw [hA', union_right_comm, union_eq_right.2 h3]
      rw [e]
      refine hco.union ⟨β 0, fun h => (mem_ball_zero_iff.1 h).ne hz, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_
      exact (isConnected_Icc (zero_le : 0 ≤ t)).image _ hc.continuousOn
  unfold P201.Reg
  rw [ptsD]; exact key

end CriticalFK.P466
