import CriticalFK.S41StatementsWeld
import CriticalFK.P439Infinity
import IGBlueprint.Lib.N53_1FinETop
import IGBlueprint.Lib.N79_1RingUnique
import MoT.Pf.S17_N7c
import MoT.S13C0D

/-! P439, part 3: consequences of `S41.OutsideMatch` for fields with finite lengths of full support: `0` goes to `0`, real points to real points,
the inverse map is again an `OutsideMatch`, and `φ` is continuous on the closed half-plane of the sphere off `K` (with `∞`, if `K` is bounded). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT Bornology
open CriticalFK.S41
open scoped ENNReal Classical

namespace CriticalFK.P439

variable {h h' : HField} {K K' : Set ℂ} {φ : ℂ → ℂ} {s : Side}

/-- Both banks have finite length and full support. -/
structure Fine (h : HField) : Prop where
  pos : ∀ s a b, 0 ≤ a → a < b → 0 < bank 2 h s (Ioo a b)
  fin : ∀ s, len 2 s h < ⊤

theorem bank_sub (h : HField) (s : Side) (A : Set ℝ) (hA : MeasurableSet A) : bank 2 h s A = bank 2 h s (A ∩ Ioi 0) := by
  unfold S41.bank
  rw [Measure.restrict_apply hA, Measure.restrict_apply (hA.inter measurableSet_Ioi), inter_assoc, inter_self]

theorem bank_all (h : HField) (s : Side) : bank 2 h s univ = len 2 s h := by
  unfold S41.bank S41.len
  rw [Measure.restrict_apply_univ, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]; rfl

theorem bank_Ioi (h : HField) (s : Side) : bank 2 h s (Ioi 0) = len 2 s h := by
  rw [← bank_all, bank_sub h s univ MeasurableSet.univ, univ_inter]

theorem bank_Iic (h : HField) (s : Side) (x : ℝ) : bank 2 h s (Iic x) = bank 2 h s (Ioc 0 x) := by
  rw [bank_sub h s _ measurableSet_Iic, Iic_inter_Ioi]

theorem Fine.lt_top (f : Fine h) (s : Side) (A : Set ℝ) : bank 2 h s A < ⊤ :=
  (measure_mono (subset_univ A)).trans_lt (bank_all h s ▸ f.fin s)

theorem Fine.lt (f : Fine h) (s : Side) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : bank 2 h s (Ioc 0 a) < bank 2 h s (Ioc 0 b) := by
  have h1 : bank 2 h s (Ioc 0 a) + bank 2 h s (Ioo a b) ≤ bank 2 h s (Ioc 0 b) := by
    rw [← measure_union (disjoint_left.2 fun z hz hz' => absurd hz.2 (not_le.2 hz'.1)) measurableSet_Ioo]
    exact measure_mono (union_subset (Ioc_subset_Ioc_right hab.le) fun z hz => ⟨ha.trans_lt hz.1, hz.2.le⟩)
  exact (ENNReal.lt_add_right (f.lt_top s _).ne (f.pos s a b ha hab).ne').trans_le h1

theorem Fine.lt_iff (f : Fine h) (s : Side) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bank 2 h s (Ioc 0 a) < bank 2 h s (Ioc 0 b) ↔ a < b := by
  refine ⟨fun h1 => ?_, f.lt s ha⟩
  by_contra! h2
  exact absurd h1 (not_lt.2 (measure_mono (Ioc_subset_Ioc_right h2)))

theorem Fine.inj (f : Fine h) (s : Side) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : bank 2 h s (Ioc 0 a) = bank 2 h s (Ioc 0 b)) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd e (f.lt s ha h1).ne
  · exact h1
  · exact absurd e (f.lt s hb h1).ne'

theorem Fine.lt_total (f : Fine h) (s : Side) {a : ℝ} (ha : 0 ≤ a) : bank 2 h s (Ioc 0 a) < len 2 s h := by
  rw [← bank_all]
  exact (f.lt s ha (lt_add_one a)).trans_le (measure_mono (subset_univ _))

theorem Fine.small (f : Fine h) (s : Side) : Tendsto (fun x => bank 2 h s (Ioc 0 x)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_measure_biInter_gt (μ := bank 2 h s) (s := fun t : ℝ => Iic t) (a := 0)
    (fun _ _ => measurableSet_Iic.nullMeasurableSet) (fun i j _ hij => Iic_subset_Iic.2 hij)
    ⟨1, one_pos, (f.lt_top s _).ne⟩
  have hI : ⋂ t > (0 : ℝ), Iic t = Iic 0 := by
    ext u; simp only [mem_iInter, mem_Iic]
    exact ⟨fun hu => le_of_forall_gt_imp_ge_of_dense hu, fun hu t ht => hu.trans (le_of_lt ht)⟩
  rw [hI, bank_Iic, Ioc_self, measure_empty] at h1
  exact h1.congr fun x => bank_Iic h s x

theorem sgn_im (s : Side) (x : ℝ) : (((s.sign * x : ℝ)) : ℂ) ∈ closedH := by
  show (0 : ℝ) ≤ (((s.sign * x : ℝ)) : ℂ).im
  rw [Complex.ofReal_im]

/-- A real number, by its sign. -/
theorem real_cases (z : ℂ) (hz : z.im = 0) : z = 0 ∨ ∃ (s : Side) (x : ℝ), 0 < x ∧ z = ((s.sign * x : ℝ) : ℂ) := by
  have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
  rcases lt_trichotomy z.re 0 with h1 | h1 | h1
  · exact Or.inr ⟨.left, -z.re, by linarith, by rw [e]; simp [Side.sign]⟩
  · left; rw [e, h1]; simp
  · exact Or.inr ⟨.right, z.re, h1, by rw [e]; simp [Side.sign]⟩

section
variable (M : OutsideMatch h h' K K' φ) (f : Fine h) (f' : Fine h')
include M

theorem open_diff : IsOpen (H \ K) := QuantumZipper.isOpen_H.sdiff M.closed.1

omit M in
theorem sub_closed (K : Set ℂ) : H \ K ⊆ closedH \ K := fun z hz => ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩

theorem sub_diff : H \ K ⊆ closedH \ K := sub_closed K

include f f' in
/-- `0` goes to `0`. -/
theorem map_zero' (h0 : (0 : ℂ) ∉ K) : φ 0 = 0 := by
  have h00 : (0 : ℂ) ∈ closedH := by show (0 : ℝ) ≤ (0 : ℂ).im; simp
  have hc := M.cont 0 ⟨h00, h0⟩
  have hx : Tendsto (fun x : ℝ => ((Side.right.sign * x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[closedH \ K] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun x : ℝ => ((Side.right.sign * x : ℝ) : ℂ) := by fun_prop
      have h1 := this.tendsto 0
      simp only [mul_zero, Complex.ofReal_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · have : Continuous fun x : ℝ => ((Side.right.sign * x : ℝ) : ℂ) := by fun_prop
      have h1 : ∀ᶠ x : ℝ in 𝓝 0, ((Side.right.sign * x : ℝ) : ℂ) ∈ Kᶜ :=
        this.continuousAt.eventually_mem (M.closed.1.isOpen_compl.mem_nhds (by simpa using h0))
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with x hx using ⟨sgn_im _ _, hx⟩
  have hl := hc.tendsto.comp hx
  refine tendsto_nhds_unique hl ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < bank 2 h' .right (Ioc 0 ε) := by
    have := f'.lt .right le_rfl hε; rwa [Ioc_self, measure_empty] at this
  filter_upwards [(f.small .right).eventually_lt_const hε', self_mem_nhdsWithin,
    (tendsto_nhdsWithin_iff.1 hx).2] with x h1 h2 h3
  obtain ⟨x', hx', e, he⟩ := M.length .right x h2 h3.2
  have h4 : x' < ε := (f'.lt_iff .right hx'.le hε.le).1 (he ▸ h1)
  show dist (φ ((Side.right.sign * x : ℝ) : ℂ)) 0 < ε
  rw [e, dist_zero_right, Complex.norm_real]
  simpa [Side.sign, abs_of_pos hx'] using h4

include f f' in
theorem map_real {z : ℂ} (hz : z ∈ closedH \ K) (h0 : z.im = 0) : (φ z).im = 0 := by
  rcases real_cases z h0 with rfl | ⟨s, x, hx, rfl⟩
  · rw [map_zero' M f f' hz.2]; simp
  · obtain ⟨x', -, e, -⟩ := M.length s x hx hz.2
    rw [e, Complex.ofReal_im]

include f f' in
/-- Along the positive reals `φ` tends to infinity, if `K` is bounded in the closed half-plane. -/
theorem to_infty {R : ℝ} (hR : ∀ z ∈ K, z ∈ closedH → ‖z‖ ≤ R) : Tendsto (fun x : ℝ => ‖φ x‖) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have h1 : bank 2 h' .right (Ioc 0 (max B 0)) < bank 2 h .right univ := by
    rw [bank_all, M.total]; exact f'.lt_total _ (le_max_right _ _)
  filter_upwards [(tendsto_measure_Iic_atTop (bank 2 h .right)).eventually_const_lt h1, eventually_gt_atTop R,
    eventually_gt_atTop 0] with x h2 h3 h4
  have h5 : ((Side.right.sign * x : ℝ) : ℂ) ∉ K := fun hk => by
    have := hR _ hk (sgn_im _ _)
    rw [Complex.norm_real] at this
    simp only [Side.sign, one_mul, Real.norm_eq_abs, abs_of_pos h4] at this
    linarith
  obtain ⟨x', hx', e, he⟩ := M.length .right x h4 h5
  rw [bank_Iic, he] at h2
  have h6 := (f'.lt_iff .right (le_max_right _ _) hx'.le).1 h2
  rw [show (x : ℂ) = ((Side.right.sign * x : ℝ) : ℂ) by simp [Side.sign], e, Complex.norm_real]
  simp only [Side.sign, one_mul, Real.norm_eq_abs, abs_of_pos hx']
  exact (le_max_left _ _).trans h6.le

include f f' in
theorem at_end {R : ℝ} (hR : ∀ z ∈ K, z ∈ closedH → ‖z‖ ≤ R) :
    Tendsto (fun z => ‖φ z‖) (cobounded ℂ ⊓ 𝓟 closedH) atTop ∧ ∃ B, ∀ v ∈ K', v ∈ closedH → ‖v‖ ≤ B :=
  end_infty (K := K) (K' := K') hR M.bij.injOn M.bij.mapsTo M.cont M.conf.1 M.conf.2 (fun _ hz h0 => map_real M f f' hz h0) (to_infty M f f' hR)

/-- The inverse map. -/
def back (K : Set ℂ) (φ : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn φ (closedH \ K)

theorem back_mem {z : ℂ} (hz : z ∈ closedH \ K') : back K φ z ∈ closedH \ K ∧ φ (back K φ z) = z :=
  ⟨Function.invFunOn_mem (M.bij.surjOn hz), Function.invFunOn_eq (M.bij.surjOn hz)⟩

theorem back_left {z : ℂ} (hz : z ∈ closedH \ K) : back K φ (φ z) = z :=
  M.bij.injOn (back_mem M (M.bij.mapsTo hz)).1 hz (back_mem M (M.bij.mapsTo hz)).2

include f f' in
/-- **The relation is symmetric.** -/
theorem symm : OutsideMatch h' h K' K (back K φ) := by
  have hmap : MapsTo (back K φ) (H \ K') H := fun z hz => by
    have hz' : z ∈ closedH \ K' := ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩
    obtain ⟨h1, h2⟩ := back_mem M hz'
    rcases (show 0 ≤ (back K φ z).im from h1.1).eq_or_lt with h3 | h3
    · have h4 := map_real M f f' h1 h3.symm
      rw [h2] at h4
      exact absurd h4 (show 0 < z.im from hz.1).ne'
    · exact h3
  have himg : φ '' (H \ K) = H \ K' := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨M.conf.2 hz, (M.bij.mapsTo (sub_diff M hz)).2⟩
    · obtain ⟨h1, h2⟩ := back_mem M (sub_closed K' hz)
      exact ⟨_, ⟨hmap hz, h1.2⟩, h2⟩
  have hinj : InjOn φ (H \ K) := M.bij.injOn.mono (sub_diff M)
  have hbe : EqOn (back K φ) (Function.invFunOn φ (H \ K)) (H \ K') := fun z hz => by
    rw [← himg] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [back_left M (sub_diff M hw), hinj.leftInvOn_invFunOn hw]
  have hdiff : DifferentiableOn ℂ (back K φ) (H \ K') := by
    have h1 := Lib.N79_1Ring.differentiableOn_invFunOn (open_diff M) M.conf.1 hinj
    rw [himg] at h1
    exact h1.congr hbe
  have hop' : IsOpen (H \ K') := QuantumZipper.isOpen_H.sdiff M.closed.2
  have hw : points (win (H \ K)) = H \ K := (open_diff M).interior_eq
  have hw' : points (win (H \ K')) = H \ K' := hop'.interior_eq
  have hWH : win (H \ K) ≤ hWin := fun w hw => (interior_subset hw).1
  have hWH' : win (H \ K') ≤ hWin := fun w hw => (interior_subset hw).1
  have cφ : Conf φ (win (H \ K)) hWin := ⟨by rw [hw]; exact M.conf.1, by rw [hw]; exact hinj, by rw [hw]; exact M.conf.2⟩
  have cb : Conf (back K φ) (win (H \ K')) (win (H \ K)) := by
    refine ⟨by rw [hw']; exact hdiff, ?_, ?_⟩
    · rw [hw']
      intro z hz w hw e
      have hz' : z ∈ φ '' (H \ K) := himg ▸ hz
      have hw' : w ∈ φ '' (H \ K) := himg ▸ hw
      obtain ⟨a, ha, rfl⟩ := hz'
      obtain ⟨b, hb, rfl⟩ := hw'
      rw [back_left M (sub_diff M ha), back_left M (sub_diff M hb)] at e; rw [e]
    · rw [hw', hw]
      intro z hz
      refine ⟨hmap hz, ?_⟩
      rw [← himg] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      rw [back_left M (sub_diff M ha)]; exact ha.2
  refine
    { closed := ⟨M.closed.2, M.closed.1⟩
      bij := ⟨fun z hz => (back_mem M hz).1, fun z hz w hw e => by
        rw [← (back_mem M hz).2, ← (back_mem M hw).2, e], fun z hz => ⟨φ z, M.bij.mapsTo hz, back_left M hz⟩⟩
      cont := ?_
      inv := ⟨φ, M.cont, fun z hz => (back_mem M hz).2⟩
      conf := ⟨hdiff, hmap⟩
      field := ?_
      total := fun s => (M.total s).symm
      length := fun s x' hx' hn => ?_ }
  · obtain ⟨ψ, h1, h2⟩ := M.inv
    refine h1.congr fun z hz => ?_
    have h3 := h2 (back_mem M hz).1
    rw [(back_mem M hz).2] at h3; exact h3.symm
  · calc chg 2 (win (H \ K')) (back K φ) h
        = chg 2 (win (H \ K')) (back K φ) (restrictField (win (H \ K)) h) := by
          rw [Pf.S17_N7.restr_eq 2 hWH, chg_comp 2 ⟨differentiableOn_id, injOn_id _, fun z hz => hWH hz⟩ cb]; rfl
      _ = chg 2 (win (H \ K')) (φ ∘ back K φ) h' := by rw [← M.field, chg_comp 2 cφ cb]
      _ = chg 2 (win (H \ K')) id h' := S13C0.chg_congr h' fun z hz => by
          rw [hw'] at hz
          exact (back_mem M ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩).2
      _ = _ := (Pf.S17_N7.restr_eq 2 hWH' h').symm
  · obtain ⟨h1, h2⟩ := back_mem M (z := ((s.sign * x' : ℝ) : ℂ)) ⟨sgn_im _ _, hn⟩
    have h3 : (back K φ ((s.sign * x' : ℝ) : ℂ)).im = 0 := by
      rcases (show 0 ≤ (back K φ ((s.sign * x' : ℝ) : ℂ)).im from h1.1).eq_or_lt with h3 | h3
      · exact h3.symm
      · have h4 : 0 < (φ (back K φ ((s.sign * x' : ℝ) : ℂ))).im := M.conf.2 ⟨h3, h1.2⟩
        rw [h2, Complex.ofReal_im] at h4; exact absurd h4 (lt_irrefl _)
    have hs : ∀ (s t : Side) (a b : ℝ), 0 < a → 0 < b → s.sign * a = t.sign * b → s = t ∧ a = b := by
      intro s t a b ha hb e
      cases s <;> cases t <;> simp only [Side.sign, one_mul, neg_mul, neg_inj] at e
      · exact ⟨rfl, e⟩
      · linarith
      · linarith
      · exact ⟨rfl, e⟩
    rcases real_cases _ h3 with e | ⟨t, x, hx, e⟩
    · rw [e] at h1 h2
      rw [map_zero' M f f' h1.2] at h2
      have h5 : s.sign * x' = 0 := by exact_mod_cast h2.symm
      rcases mul_eq_zero.1 h5 with h6 | h6
      · cases s <;> simp [Side.sign] at h6
      · exact absurd h6 hx'.ne'
    · rw [e] at h1 h2 ⊢
      obtain ⟨x'', hx'', e1, e2⟩ := M.length t x hx h1.2
      rw [e1] at h2
      obtain ⟨rfl, rfl⟩ := hs _ _ _ _ hx'' hx' (by exact_mod_cast h2)
      exact ⟨x, hx, rfl, e2.symm⟩

include f f' in
/-- Points of the real line at the same length. -/
theorem corr_real {s : Side} {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') (e : bank 2 h s (Ioc 0 x) = bank 2 h' s (Ioc 0 x')) :
    (((s.sign * x : ℝ) : ℂ) ∈ K ↔ ((s.sign * x' : ℝ) : ℂ) ∈ K') ∧
      (((s.sign * x : ℝ) : ℂ) ∉ K → φ ((s.sign * x : ℝ) : ℂ) = ((s.sign * x' : ℝ) : ℂ)) := by
  have key : ∀ {h h' : HField} {K K' : Set ℂ} {φ : ℂ → ℂ} {x x' : ℝ}, OutsideMatch h h' K K' φ → Fine h' → 0 < x → 0 < x' →
      bank 2 h s (Ioc 0 x) = bank 2 h' s (Ioc 0 x') → ((s.sign * x : ℝ) : ℂ) ∉ K →
      φ ((s.sign * x : ℝ) : ℂ) = ((s.sign * x' : ℝ) : ℂ) ∧ ((s.sign * x' : ℝ) : ℂ) ∉ K' := by
    intro h h' K K' φ x x' M f' hx hx' e hn
    obtain ⟨x'', hx'', e1, e2⟩ := M.length s x hx hn
    obtain rfl := f'.inj s hx''.le hx'.le (e2.symm.trans e)
    exact ⟨e1, e1 ▸ (M.bij.mapsTo ⟨sgn_im _ _, hn⟩).2⟩
  refine ⟨not_iff_not.1 ⟨fun hn => (key M f' hx hx' e hn).2, fun hn => (key (symm M f f') f hx' hx e.symm hn).2⟩,
    fun hn => (key M f' hx hx' e hn).1⟩

end

end CriticalFK.P439
