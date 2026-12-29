import CriticalFK.P105Match
import CriticalFK.P106Readout

/-! P105: the clock and the observed cuts of a branch in a new scale. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H cayley
open scoped ENNReal NNReal
namespace CriticalFK.P105
open CriticalFK.S05
open QuantumZipper (H)
open P106 (Gen Vd ct d0 Ps SL Fine PN IT FD FL QC QT AT OB CN CA)
open S04 (DiskAut autMap diskState)
open MoT.Anc6 (ofStrip)
open P88 (moved)

variable {c : ℝ≥0} {g g' : Geometry} {γ : ℝ}

/-- The chart of the cut with probe `n`. -/
def chart (n : ℕ) (g : Geometry) : ℂ → ℂ := componentChart (bornRegion d0 g (rationalPoint n))

/-- The fields of all cuts are fine. -/
def GoodF (hs : S04.Subcritical γ) (h : S04.StripField) (g : Geometry) : Prop :=
  ∀ n, Vd n g → ofStrip γ (cutField γ h (chart n g)) ∈ fineSet hs

theorem fd_eq (hg : Gen g) {n : ℕ} (hv : Vd n g) (h : S04.StripField) :
    FD γ n (h, g) = diskState γ (cutField γ h (chart n g)) := (P106.FD_eq γ hg hv h).symm

/-- The incoming access is a limit. -/
theorem pin (hg : Gen g) {n : ℕ} (hv : Vd n g) : (𝓝[{s | IT n g s}] (ct (rationalPoint n) g)).NeBot ∧
    Tendsto (fun s => primePreimage (chart n g) (parentTrace d0 g s)) (𝓝[{s | IT n g s}] (ct (rationalPoint n) g)) (𝓝 (PN n g)) ∧
    ‖PN n g‖ = 1 := by
  rcases P106.cut_iff hg 1 0 n with ⟨-, c, hc, e1, -, -, -, -, e2, e3⟩ | ⟨h, -⟩
  · obtain ⟨k1, k2, k5, -⟩ := P112.pinch_run (P107.marks 0) hg.tame hg.full0 hc
    have k3 : incomingTimes (fieldParent 0) g c = {s | IT n g s} := by
      unfold incomingTimes P106.IT
      rw [e1, e2, e3]; rfl
    have k4 : incomingPrime (fieldParent 0) g c = PN n g := P106.PN_eq e1 e2 e3
    rw [k3, e1] at k1
    rw [k3, k4, e1, e3] at k2
    rw [k4] at k5
    exact ⟨k1, k2, k5⟩
  · exact absurd hv h

/-- Sums along a one to one relation. -/
theorem match_sum {M : ℕ → ℕ → Prop} {f' f : ℕ → ℝ≥0∞} (hl : ∀ n', f' n' ≠ 0 → ∃ n, M n' n) (hr : ∀ n, f n ≠ 0 → ∃ n', M n' n)
    (ir : ∀ {n' n m}, M n' n → M n' m → n = m) (il : ∀ {n' n m'}, M n' n → M m' n → n' = m')
    (e : ∀ {n' n}, M n' n → f' n' = f n) : ∑' n, f' n = ∑' n, f n := by
  choose! r hr' using hr
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => r x.1) ?_ ?_ ?_
  · intro a b k
    have h1 := hr' _ a.2
    rw [show r a.1 = r b.1 from k] at h1
    exact Subtype.ext (ir h1 (hr' _ b.2))
  · intro n' hn'
    obtain ⟨n, m⟩ := hl n' hn'
    have hn : f n ≠ 0 := by rw [← e m]; exact hn'
    exact ⟨⟨n, hn⟩, il (hr' _ hn) m⟩
  · intro x
    exact e (hr' _ x.2)

namespace Two.Mt
variable {T : Two c g g'} {n' n : ℕ} (M : Two.Mt T n' n)
include M

/-- The two charts of a cut. -/
theorem charts : ∃ θ : DiskAut, ∀ z, ‖z‖ ≤ 1 → autMap T.aut (chart n' g' z) = chart n g (autMap θ z) := by
  refine P105.charts (P106.cut_chart T.hg M.2.1) (P106.cut_chart T.hg' M.1) T.aut (P106.cut_sub g' _) ?_
  rw [M.born_eq]
  exact T.born 0 0 M.k'.disk

variable {θ : DiskAut} (hθ : ∀ z, ‖z‖ ≤ 1 → autMap T.aut (chart n' g' z) = chart n g (autMap θ z))
include hθ

omit hθ in
theorem chart_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖chart n' g' z‖ ≤ 1 := by
  have c' := P106.cut_chart T.hg' M.1
  have h1 : chart n' g' z ∈ closure (bornRegion d0 g' (rationalPoint n')) := c'.img ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz)
  have h2 := closure_mono (P106.cut_sub g' _) h1
  rw [P112.closureD] at h2
  exact mem_closedBall_zero_iff.1 h2

theorem values {s : ℝ≥0} {q : ℂ} (hq : ‖q‖ = 1) :
    chart n g (autMap θ q) = parentTrace d0 g (c * s) ↔ chart n' g' q = parentTrace d0 g' s := by
  rw [← hθ q hq.le, show parentTrace d0 g (c * s) = _ from (T.trace 0 0 s).symm]
  exact ⟨fun k => P88.aut_inj _ (M.chart_le hq.le) (Two.trace_mem 0 T.hg' s) k, fun k => congrArg _ k⟩

theorem unique {s : ℝ≥0} : (∃! q, q ∈ S04.boundaryCircle ∧ chart n g q = parentTrace d0 g (c * s)) ↔
    ∃! q, q ∈ S04.boundaryCircle ∧ chart n' g' q = parentTrace d0 g' s := by
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, h3⟩
    have h1' : ‖q‖ = 1 := h1
    have e : autMap θ (autMap (P88.autI θ) q) = q := P88.autMap_autI θ h1'.le
    have h4 : ‖autMap (P88.autI θ) q‖ = 1 := P88.autMap_circle _ h1'
    refine ⟨autMap (P88.autI θ) q, ⟨h4, (M.values hθ h4).1 (by rw [e]; exact h2)⟩, ?_⟩
    rintro r ⟨hr, hr'⟩
    have hr1 : ‖r‖ = 1 := hr
    refine P88.aut_inj θ hr1.le h4.le ?_
    rw [e]
    exact h3 _ ⟨P88.autMap_circle θ hr1, (M.values hθ hr1).2 hr'⟩
  · rintro ⟨q, ⟨h1, h2⟩, h3⟩
    have h1' : ‖q‖ = 1 := h1
    refine ⟨autMap θ q, ⟨P88.autMap_circle θ h1', (M.values hθ h1').2 h2⟩, ?_⟩
    rintro r ⟨hr, hr'⟩
    have hr1 : ‖r‖ = 1 := hr
    have e : autMap θ (autMap (P88.autI θ) r) = r := P88.autMap_autI θ hr1.le
    have h4 : ‖autMap (P88.autI θ) r‖ = 1 := P88.autMap_circle _ hr1
    rw [← e]
    exact congrArg _ (h3 _ ⟨h4, (M.values hθ h4).1 (by rw [e]; exact hr')⟩)

theorem incoming (s : ℝ≥0) : IT n g (c * s) ↔ IT n' g' s := by
  unfold P106.IT
  have hc : 0 < c := pos_iff_ne_zero.2 T.ne
  rw [M.time]
  refine and_congr (mul_lt_mul_iff_right₀ hc) (and_congr (not_congr ?_) (M.unique hθ))
  rw [show parentTrace d0 g (c * s) = _ from (T.trace 0 0 s).symm, show parentTrace d0 g (c * _) = _ from (T.trace 0 0 _).symm]
  exact ⟨fun k => P88.aut_inj _ (Two.trace_mem 0 T.hg' _) (Two.trace_mem 0 T.hg' _) k, fun k => congrArg _ k⟩

/-- The incoming access moves with the chart. -/
theorem prime : PN n g = autMap θ (PN n' g') := by
  obtain ⟨-, h2, -⟩ := pin T.hg M.2.1
  obtain ⟨h1', h2', h3'⟩ := pin T.hg' M.1
  have hm : Tendsto (fun s => c * s) (𝓝[{s | IT n' g' s}] (ct (rationalPoint n') g')) (𝓝[{s | IT n g s}] (ct (rationalPoint n) g)) := by
    rw [M.time]
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using (M.incoming hθ s).2 hs
  have k1 := h2.comp hm
  have k2 := ((P104.cont_autMap θ h3'.le).tendsto).comp h2'
  refine tendsto_nhds_unique (k1.congr' ?_) k2
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨q, ⟨hq, e⟩, hu⟩ := hs.2.2
  have hq1 : ‖q‖ = 1 := hq
  have a1 := P112.prime_spec (P106.cut_chart T.hg' M.1) ⟨q, hq1, e⟩
  have a2 := P112.prime_spec (P106.cut_chart T.hg M.2.1) ⟨_, P88.autMap_circle θ hq1, (M.values hθ hq1).2 e⟩
  have a3 := ((M.unique hθ).2 hs.2.2).unique ⟨a2.1, a2.2⟩ ⟨P88.autMap_circle θ a1.1, (M.values hθ a1.1).2 a1.2⟩
  exact a3

variable {u : ℝ} (hu : Real.exp u = √(c : ℝ)) (hs : S04.Subcritical γ) {h : S04.StripField} (hG : GoodF hs h g)
include hu

theorem moved_field : ofStrip γ (cutField γ (slideF γ u h) (chart n' g')) = moved γ θ (ofStrip γ (cutField γ h (chart n g))) :=
  cut_moved (P106.cut_chart T.hg M.2.1) (P106.cut_chart T.hg' M.1) (P106.cut_sub g _) (P106.cut_sub g' _) T.a_pos hu h hθ

include hG
theorem length : FL γ n' (slideF γ u h, g') = FL γ n (h, g) := by
  unfold P106.FL
  rw [fd_eq T.hg' M.1, fd_eq T.hg M.2.1, state_perimeter hs (M.moved_field hθ hu) (hG n M.2.1)]

theorem root {F : S05.D → ℝ≥0∞} (hF : RootInvariant γ F) :
    F (FD γ n' (slideF γ u h, g'), PN n' g') = F (FD γ n (h, g), PN n g) := by
  rw [M.prime hθ, fd_eq T.hg' M.1, fd_eq T.hg M.2.1]
  exact (state_root hs (M.moved_field hθ hu) (hG n M.2.1) hF (pin T.hg' M.1).2.2).symm

end Two.Mt

namespace Two
variable (T : Two c g g') {u : ℝ} (hu : Real.exp u = √(c : ℝ)) (hs : S04.Subcritical γ) {h : S04.StripField} (hG : GoodF hs h g)
include T hu hG

theorem good : GoodF hs (slideF γ u h) g' := fun n' hv => by
  obtain ⟨n, M⟩ := T.left hv
  obtain ⟨θ, hθ⟩ := M.charts
  exact state_fine hs (M.moved_field hθ hu) (hG n M.2.1)

theorem count (k : ℕ) (s : ℝ≥0) : CN γ k ((slideF γ u h, g'), s) = CN γ k ((h, g), c * s) := by
  unfold P106.CN
  congr 1
  have hc : 0 < c := pos_iff_ne_zero.2 T.ne
  have H : ∀ {n' n}, Mt T n' n → ((Vd n' g' ∧ Ps n' g' ∧ ct (rationalPoint n') g' ∈ Ioc (0 : ℝ≥0) s ∧
      FL γ n' (slideF γ u h, g') ∈ Ioc ((1 / 2 : ℝ) ^ k) (2 * (1 / 2 : ℝ) ^ k)) ↔ (Vd n g ∧ Ps n g ∧ ct (rationalPoint n) g ∈ Ioc (0 : ℝ≥0) (c * s) ∧
      FL γ n (h, g) ∈ Ioc ((1 / 2 : ℝ) ^ k) (2 * (1 / 2 : ℝ) ^ k))) := fun {n' n} M => by
    obtain ⟨θ, hθ⟩ := M.charts
    rw [M.length hθ hu hs hG, M.pos, M.time]
    refine and_congr (iff_of_true M.1 M.2.1) (and_congr_right fun _ => and_congr_left fun _ => ?_)
    exact and_congr (by simp [hc]) (mul_le_mul_iff_right₀ hc).symm
  refine Set.ncard_congr (fun n' hn => (T.left hn.1).choose) (fun n' hn => (H (T.left hn.1).choose_spec).1 hn) ?_ ?_
  · intro a b ha hb e
    have h1 := (T.left ha.1).choose_spec
    have h2 := (T.left hb.1).choose_spec
    rw [e] at h1
    exact h1.inj_left h2
  · intro n hn
    obtain ⟨n', M⟩ := T.right hn.1
    have hn' := (H M).2 hn
    exact ⟨n', hn', (T.left hn'.1).choose_spec.inj_right M⟩

theorem clock (s : ℝ≥0) : QC γ ((slideF γ u h, g'), s) = QC γ ((h, g), c * s) := by
  unfold P106.QC
  simp only [T.count hu hs hG]

theorem complete (t : ℝ≥0) : c * CA γ t (slideF γ u h, g') = CA γ t (h, g) := by
  unfold P106.CA
  rw [coe_mul_sInf]
  congr 1
  ext s
  simp only [mem_image, mem_ofPred_eq, T.clock hu hs hG]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact hr
  · intro hr
    exact ⟨c⁻¹ * s, by rw [mul_inv_cancel_left₀ T.ne]; exact hr, mul_inv_cancel_left₀ T.ne _⟩

theorem birth_clock {n' n : ℕ} (M : Mt T n' n) : QT γ n' (slideF γ u h, g') = QT γ n (h, g) := by
  show (QC γ ((slideF γ u h, g'), ct (rationalPoint n') g')).toNNReal = (QC γ ((h, g), ct (rationalPoint n) g)).toNNReal
  rw [T.clock hu hs hG, M.time]

theorem atom (hF : Fine g) (hF' : Fine g') {n' n : ℕ} (M : Mt T n' n) {F : CutAtom → ℝ≥0∞} (hFi : CutInvariant γ F) :
    F (AT γ n' (slideF γ u h, g')) = F (AT γ n (h, g)) := by
  classical
  obtain ⟨θ, hθ⟩ := M.charts
  have e1 : decide (g' ∈ SL (rationalPoint n')) = decide (g ∈ SL (rationalPoint n)) := decide_eq_decide.2 (M.side hF hF').symm
  have e2 : decide (Ps n' g') = decide (Ps n g) := decide_eq_decide.2 M.pos.symm
  have e3 := M.length hθ hu hs hG
  have e4 := T.birth_clock hu hs hG M
  have e5 := M.root hθ hu hs hG (hFi (QT γ n (h, g) : ℝ) (decide (g ∈ SL (rationalPoint n))) (decide (Ps n g)) (FL γ n (h, g)))
  have k : AT γ n' (slideF γ u h, g') = ((QT γ n (h, g) : ℝ), decide (g ∈ SL (rationalPoint n)), decide (Ps n g), FL γ n (h, g),
      (FD γ n' (slideF γ u h, g'), PN n' g')) := by
    refine Prod.ext (congrArg (fun x : ℝ≥0 => (x : ℝ)) e4) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext e3 rfl)))
    · exact Eq.trans (by congr) e1
    · exact Eq.trans (by congr) e2
  rw [k]
  refine e5.trans (congrArg F ?_)
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · show decide _ = decide _; congr
  · show decide _ = decide _; congr

theorem integral (hF : Fine g) (hF' : Fine g') (t : ℝ≥0) {n' n : ℕ} (M : Mt T n' n) {F : CutAtom → ℝ≥0∞} (hFm : Measurable F)
    (hFi : CutInvariant γ F) : ∫⁻ x, F x ∂OB γ t n' (slideF γ u h, g') = ∫⁻ x, F x ∂OB γ t n (h, g) := by
  have e : (Vd n' g' ∧ QT γ n' (slideF γ u h, g') ≤ t) ↔ (Vd n g ∧ QT γ n (h, g) ≤ t) := by
    rw [T.birth_clock hu hs hG M]; exact and_congr_left fun _ => iff_of_true M.1 M.2.1
  unfold P106.OB
  by_cases k : Vd n g ∧ QT γ n (h, g) ≤ t
  · rw [ite_eq_left (e.2 k), ite_eq_left k, lintegral_dirac' _ hFm, lintegral_dirac' _ hFm]
    exact T.atom hu hs hG hF hF' M hFi
  · rw [ite_eq_right (fun x => k (e.1 x)), ite_eq_right k]

omit T hu hG in
theorem valid {t : ℝ≥0} {F : CutAtom → ℝ≥0∞} {n : ℕ} {p : S04.StripField × Geometry} (k : ∫⁻ x, F x ∂OB γ t n p ≠ 0) : Vd n p.2 := by
  by_contra hv
  refine k ?_
  unfold P106.OB
  rw [ite_eq_right fun x => hv x.1, lintegral_zero_measure]

/-- **The observed cuts are the same up to the choice of the disks.** -/
theorem observed (hF : Fine g) (hF' : Fine g') (t : ℝ≥0) :
    SameCutObservations γ (observedCuts (pinchRun γ (fieldParent (slideF γ u h)) g') t) (observedCuts (pinchRun γ (fieldParent h) g) t) := by
  intro F hFm hFi
  have e' := P106.observed_eq hF' γ t (slideF γ u h)
  have e := P106.observed_eq hF γ t h
  have k : ∑' n, ∫⁻ x, F x ∂OB γ t n (slideF γ u h, g') = ∑' n, ∫⁻ x, F x ∂OB γ t n (h, g) :=
    match_sum (M := Mt T) (fun n' k => T.left (valid (p := (slideF γ u h, g')) k)) (fun n k => T.right (valid (p := (h, g)) k))
      (fun h1 h2 => h1.inj_right h2) (fun h1 h2 => h1.inj_left h2) fun M => T.integral hu hs hG hF hF' t M hFm hFi
  calc _ = ∫⁻ x, F x ∂(Measure.sum fun n => OB γ t n (slideF γ u h, g')) := congrArg (fun m => ∫⁻ x, F x ∂m) e'
    _ = ∑' n, ∫⁻ x, F x ∂OB γ t n (slideF γ u h, g') := lintegral_sum_measure _ _
    _ = ∑' n, ∫⁻ x, F x ∂OB γ t n (h, g) := k
    _ = ∫⁻ x, F x ∂(Measure.sum fun n => OB γ t n (h, g)) := (lintegral_sum_measure _ _).symm
    _ = _ := congrArg (fun m => ∫⁻ x, F x ∂m) e.symm

/-- **The strip which remains is the same strip in the moved coordinate.** -/
theorem remaining (t : ℝ≥0) : remainingStrip γ (slideF γ u h) g' t = slideF γ u (remainingStrip γ h g t) := by
  have e1 : ∀ (h : S04.StripField) {g : Geometry} (hg : Gen g), remainingStrip γ h g t = chg γ quantumStrip (P106.tc g (CA γ t (h, g))) h :=
    fun h g hg => by rw [P106.remaining_eq hg, P106.tn_eq hg]
  have hcf : ∀ {g : Geometry} (hg : Gen g) (s : ℝ≥0), Conf (P106.tc g s) quantumStrip quantumStrip := fun hg s => P106.tn_eq hg s ▸ P106.tn_conf _
  rw [e1 _ T.hg', e1 _ T.hg]
  unfold slideF
  rw [chg_comp γ (S06P9.conf_add u) (hcf T.hg' _), chg_comp γ (hcf T.hg _) (S06P9.conf_add u)]
  refine S03S2.chg_congr' γ (fun z hz => ?_) _
  have hc := T.complete hu hs hG t
  unfold slideF at hc
  show Complex.log (QuantumZipper.fwdMapInv (P106.drv g') _ (Complex.exp z)) + (u : ℂ) =
    Complex.log (QuantumZipper.fwdMapInv (P106.drv g) _ (Complex.exp (z + u)))
  have hz' : Complex.exp z ∈ H := P106.exp_mem hz
  have h1 := QuantumZipper.RS.fwdMapInv_scale T.hg.drv_cont T.hg.drv_zero T.a_pos (NNReal.coe_nonneg (CA γ t (chg γ quantumStrip (fun z => z + (u : ℂ)) h, g'))) hz'
  rw [← T.drv_eq, Two.sq, ← NNReal.coe_mul, hc] at h1
  have e2 : Complex.exp (z + u) = (√(c : ℝ) : ℂ) * Complex.exp z := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, hu, mul_comm]
  rw [h1, e2]
  set w := QuantumZipper.fwdMapInv (P106.drv g) (CA γ t (h, g)) ((√(c : ℝ) : ℂ) * Complex.exp z)
  have ha := T.a_pos
  have hw : w ≠ 0 := by
    have hm := (P106.conf g (CA γ t (h, g))).2.mapsTo (T.memH hz')
    rw [P106.Wr_eq T.hg.ok] at hm
    exact fun k => by
      have : (0 : ℝ) < w.im := hm.1
      rw [k] at this; simp at this
  have e3 : w / (√(c : ℝ) : ℂ) = (((√(c : ℝ))⁻¹ : ℝ) : ℂ) * w := by rw [Complex.ofReal_inv, div_eq_inv_mul]
  rw [e3, Complex.log_ofReal_mul (inv_pos.2 ha) hw, Real.log_inv, ← hu, Real.log_exp]
  push_cast; ring

end Two

end CriticalFK.P105
