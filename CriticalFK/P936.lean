import CriticalFK.P936Seen
import CriticalFK.P936Sphere
import CriticalFK.P616Plan

/-! P936: `P616.Gap3`. Both halves of the loop in the sphere are `Charted`; the disk says that the two lengths are one measure on the loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P936
open S49 ST3 S04 P616 Lib.SphereTopology

theorem invSphere_eq : invSphere = (invertHomeo : Sph → Sph) := by
  funext x
  by_cases h1 : x = pole
  · rw [h1]; simp only [invSphere, if_true]; exact invert_pole.symm
  by_cases h2 : x = pt 0
  · rw [invSphere, if_neg h1, if_pos h2, h2]; exact invert_pt_zero.symm
  · rw [invSphere, if_neg h1, if_neg h2]
    induction x using OnePoint.rec with
    | infty => exact (h1 rfl).elim
    | coe z => exact (invert_pt_of_ne fun h => h2 (congrArg pt h)).symm

/-- A chart of the outside, in which lengths are covariant. -/
theorem outer_side {y y' : Ball} (hy : FlipOf y y') {L L' : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L)
    (hL : L'.trace = invSphere '' L.trace) {p' : ℂ} {I' : Core} (F : Inner deletedPlane y'.1 y'.2 L' p' I') :
    ∃ a, RingChart 0 (outside deletedPlane L) (flat L.trace) p'⁻¹ a ∧ I'.1 = chg 2 pWin a y.1 := by
  obtain ⟨b, hb, hI, -, -⟩ := F.chart
  rw [invSphere_eq] at hL
  refine ⟨_, invert_chart hs hp h0 hL hb, ?_⟩
  rw [hI, hy.1]
  have hc : Conf inv deletedPlane deletedPlane := P626.conf_inverse
  exact chg_comp 2 hc (P626.ringChart_conf hb (P626.inner_subset_deleted L')) y.1

/-- **The lengths of the two sides are one measure on the loop**, in one pair of charts. -/
theorem sides_agree {y : Ball} {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L)
    {p₁ p₂ : ℂ} {a b : ℂ → ℂ} (ha : RingChart 0 (outside deletedPlane L) (flat L.trace) p₁ a)
    (hb : RingChart 0 (inside L) (flat L.trace) p₂ b) (Ca : Charted (chg 2 pWin a y.1)) (Cb : Charted (chg 2 pWin b y.1))
    {s' : ℝ} (Ha : CircleLength (circleLen 2 (chg 2 pWin a y.1)) s')
    {K : ℝ} {c : ℂ} {x : Core} {M : Loop} {q : ℂ} {O : Rim} {I : Core} (S : Seen K c x y) (hLK : L.trace ⊆ S43.disk (Real.exp K))
    (hM : M.trace = P616.turn c '' L.trace) (H : LoopHole pWin (pt 1) x.1 x.2 M q O I) :
    (circleLen 2 (chg 2 pWin b y.1)).map b = (circleLen 2 (chg 2 pWin a y.1)).map a := by
  have hc := S.scale.1
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨g, hg, hI, -, -⟩ := H.inner
  obtain ⟨f, hf, -, hO, -, -⟩ := H.outer
  have hcb {z : ℂ} (hz : c⁻¹ * z ∈ ball (0 : ℂ) (Real.exp K)) : ‖z‖ < ‖c‖ * Real.exp K := by
    rwa [mem_ball_zero_iff, norm_mul, norm_inv, inv_mul_lt_iff₀ hcn] at hz
  have hedge : MapsTo f boundaryCircle (ball 0 (‖c‖ * Real.exp K)) := fun z hz => by
    refine mem_ball_zero_iff.2 (hcb (flat_disk hLK ((turn_flat hc hM _).1 ?_)))
    rw [mul_inv_cancel_left₀ hc]; exact hf.edge ▸ mem_image_of_mem f hz
  obtain ⟨n, hn, hsmall⟩ := collar_small hf.radius.2 hf.radius.1 hf.cont hedge
  have hOn : O.2.1 n = chg 2 (ringWin (radius n)) f x.1 := by rw [hO, rimFields, if_pos hn]
  have hin : inside M ⊆ points pWin := P613.inner_in_window (Or.inl rfl) H.simple H.sub
  have e₁ := seen_length S hM hb (P626.inner_subset_deleted L) (P613.inverse_edge_inner hs hp h0 hb) Cb hg hin
    (fun z => (turn_inside hc hs hp hM z).1) le_rfl one_pos (fun z hz => hcb (inside_disk (Real.exp_pos K) hLK
      ((turn_inside hc hs hp hM _).1 (by rw [mul_inv_cancel_left₀ hc]; exact hg.image ▸ mem_image_of_mem g hz))))
  have e₂ := seen_length S hM ha inter_subset_left (P613.inverse_edge_sphere hs hp h0 ha).2 Ca hf inter_subset_left
    (fun z hz => turn_outside hc hs hp hM hz) hn (radius_mem n).2 hsmall
  have cg : ContinuousOn g boundaryCircle := hg.cont.mono subset_union_right
  have cf : ContinuousOn f boundaryCircle := hf.cont.mono subset_union_right
  have hν : CircleLength (circleLen 2 (O.2.1 n)) s' := by
    rw [hOn]
    refine circleLength_other (a := fun z => c⁻¹ * f z) Ha (P625.length_supported _) (continuousOn_const.mul cf)
      (ha.cont.mono subset_union_right) (fun z hz w hw h => hf.inj (Or.inr hz) (Or.inr hw) (mul_left_cancel₀ (inv_ne_zero hc) h))
      (ha.inj.mono subset_union_right) ?_ e₂.symm
    rw [ha.edge]
    ext z
    rw [← turn_flat hc hM, ← hf.edge]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (mul_inv_cancel_left₀ hc _).symm⟩
    · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by show c⁻¹ * f w = z; rw [h, inv_mul_cancel_left₀ hc]⟩
  obtain ⟨hper, hlab⟩ := H.match_len n hn
  have hν' : CircleLength (circleLen 2 (O.2.1 n)) (perim 2 I.1).toReal :=
    ⟨hν.1, hper.trans (ENNReal.ofReal_toReal H.finite.1.2.1.ne).symm, hν.2.2⟩
  have hm := measures_of_labels (ENNReal.toReal_pos H.finite.1.1.ne' H.finite.1.2.1.ne) H.finite.2 hν' cf cg (hlab f g hf hg)
  have mc : Measurable fun z : ℂ => c⁻¹ * z := by fun_prop
  rw [← e₁, ← e₂, ← hOn]
  have h1 := AEMeasurable.map_map_of_aemeasurable mc.aemeasurable (push_aem I.1 cg)
  have h2 := AEMeasurable.map_map_of_aemeasurable mc.aemeasurable (push_aem (O.2.1 n) cf)
  rw [hI] at h1 hm
  exact h1.symm.trans ((congrArg (Measure.map fun z : ℂ => c⁻¹ * z) hm).trans h2)

theorem Gap3_of : CriticalFK.P616.Gap3 := by
  intro y L R p hpL
  obtain ⟨p₂, I₀, N⟩ := R.near
  obtain ⟨y', hy, L', p', I', hL, F⟩ := R.far
  obtain ⟨K, c, x, M, q, O, I, S, hLK, hM, H⟩ := R.disk
  have hs := N.simple
  have h0 := N.around
  have hp : pole ∉ L.trace := by
    intro h
    obtain ⟨z, -, he⟩ := N.sub h
    exact OnePoint.coe_ne_infty z he
  obtain ⟨b₀, hb₀, hI₀, -, -⟩ := N.chart
  obtain ⟨a₀, ha₀, hI'⟩ := outer_side hy hs hp h0 hL F
  have Cb := N.charted
  have Ca := F.charted
  have Hb := N.finite.2
  have Ha := F.finite.2
  obtain ⟨⟨hpos, hlt, -⟩, -⟩ := N.finite
  rw [hI₀] at Cb Hb hpos hlt
  rw [hI'] at Ca Ha
  have hagree := sides_agree hs hp h0 ha₀ hb₀ Ca Cb Ha S hLK hM H
  have hinner (b : ℂ → ℂ) (hb : RingChart 0 (inside L) (flat L.trace) p b) :
      (circleLen 2 (chg 2 pWin b y.1)).map b = (circleLen 2 (chg 2 pWin b₀ y.1)).map b₀ :=
    physical hb₀ (P626.inner_subset_deleted L) (P613.inverse_edge_inner hs hp h0 hb₀) Cb le_rfl one_pos hb.hol hb.cont hb.inj
      (fun z hz => hb.image ▸ mem_image_of_mem b hz) hb.edge
  refine sphere_hole hs N.sub h0 (R.disjoint.1) R.good R.finite hpL ?_ ?_
  · intro b hb
    have h := circleLength_other Hb (P625.length_supported (chg 2 pWin b y.1)) (hb.cont.mono subset_union_right)
      (hb₀.cont.mono subset_union_right) (hb.inj.mono subset_union_right) (hb₀.inj.mono subset_union_right)
      (hb.edge.trans hb₀.edge.symm) (hinner b hb).symm
    have hper : perim 2 (chg 2 pWin b y.1) = perim 2 (chg 2 pWin b₀ y.1) := h.2.1.trans (ENNReal.ofReal_toReal hlt.ne)
    rw [hper]
    exact ⟨⟨hpos, hlt⟩, h⟩
  · intro a b ha hb n
    have hsub : ring (radius n) ⊆ ring 0 := fun z hz => ⟨(radius_mem n).1.trans_lt hz.1, hz.2⟩
    have hsub' : ring (radius n) ∪ boundaryCircle ⊆ ring 0 ∪ boundaryCircle := union_subset_union_left _ hsub
    rw [hinner b hb, hagree]
    exact (physical ha₀ inter_subset_left (P613.inverse_edge_sphere hs hp h0 ha₀).2 Ca (radius_mem n).1 (radius_mem n).2
      (ha.hol.mono hsub) (ha.cont.mono hsub') (ha.inj.mono hsub') (fun z hz => ha.image ▸ mem_image_of_mem a (hsub hz)) ha.edge).symm

end CriticalFK.P936

#print axioms CriticalFK.P936.Gap3_of
