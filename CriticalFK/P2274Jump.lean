import CriticalFK.P2274Read
import CriticalFK.P2027Pair
import CriticalFK.P1992Rim
import CriticalFK.P2042

/-! P2274, part 4: **lengths of one caller and of its image**, where the real fields agree off the balls up to the similarity and the constant τ: the rim (`rim_off`; the rim may pass through the pole, which
has no length) and a piece whose frontier misses the balls (`peri_moved`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2274
open S11 P223 MoT S05
open S04 (DiskAut autMap boundaryCircle)
open P231 (ChartsVia gm)
open P701 (affineSphere)
open P1897 (bk af mvC mvC_fits mvC_pulls mvC_embed)
open P2027 (offBall)
open P2028 (LocalLengths)
open P2085 (lng aff_same)
open P1998 (seen)
open P2042 (Caller)
open P1552 (piece)
open K13 (Data)

variable {q q' : QuantumChart} {D : Window} {z a : ℂ} {S : Finset ℂ} {ρ τ : ℝ}

theorem balls_closed (S : Finset ℂ) (ρ : ℝ) : IsClosed (P1899.balls S ρ) :=
  ((S.finite_toSet.isCompact_biUnion fun s _ => isCompact_closedBall s ρ).image OnePoint.continuous_coe).isClosed

/-- What is used of the two real fields off the balls. -/
def RealOff (z a : ℂ) (S : Finset ℂ) (ρ τ : ℝ) (L L' : PlaneField) : Prop :=
  restrictField (offBall S ρ) L' = restrictField (offBall S ρ) (shift (S03F1.comp ⊤ (af z a) L) (2 * Real.log ‖a‖ + τ))

/-- **The rim.** -/
theorem rim_off (ha : a ≠ 0) (f : Fits q D) (f' : Fits q' (bk z a D)) {L L' : PlaneField} (p : q.Pulls 2 L (unitField 2 q.disk)) (p' : q'.Pulls 2 L' (unitField 2 q'.disk))
    (g : GoodDisk q.disk) (g' : GoodDisk q'.disk) (hL : RealOff z a S ρ τ L L') (hr : ∀ v, ‖v‖ = 1 → q'.embed v ≠ pole → q'.embed v ∉ P1899.balls S ρ)
    {A : DiskAut} (hA : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, affineSphere z a (q'.embed v) = q.embed (autMap A v)) :
    (q'.disk.2.2 : Measure ℂ).map (autMap A) = ENNReal.ofReal (Real.exp τ) • (q.disk.2.2 : Measure ℂ) := by
  obtain ⟨n1, n2⟩ := P2027.both_off ha f f' g g' hr
  have mf := (P1917.aff z a ha).continuous.measurable
  have eO : P1917.aff z a ha '' onSphere (offBall S ρ) = onSphere (seen z a (offBall S ρ)) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [← aff_same ha]; exact (P1990.aff_mem ha _ v).2 hv
    · intro hw
      refine ⟨(P1917.aff z a ha).symm w, (P1990.aff_mem (z := z) ha _ _).1 ?_, Homeomorph.apply_symm_apply _ w⟩
      rw [aff_same ha, Homeomorph.apply_symm_apply]; exact hw
  have Ls : (lng q').map (P1917.aff z a ha) = ENNReal.ofReal (Real.exp τ) • lng q := by
    have h1 := P1897.length_moved ha f f' rfl τ p p' hL g g'
    rw [eO] at h1
    rw [show (q'.disk.2.2 : Measure ℂ).map q'.embed = lng q' from rfl, show (q.disk.2.2 : Measure ℂ).map q.embed = lng q from rfl,
      Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 n2 |>.mono fun _ h => not_not.1 h),
      Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 n1 |>.mono fun _ h => not_not.1 h)] at h1
    exact h1
  have E := P229.fits_emb f
  have mC : MeasurableSet (Metric.closedBall (0 : ℂ) 1) := Metric.isClosed_closedBall.measurableSet
  have o : ∀ᵐ x ∂(q.disk.2.2 : Measure ℂ), x ∈ Metric.closedBall (0 : ℂ) 1 := by
    obtain ⟨s, -, c1, -⟩ := g.circle
    exact (measure_eq_zero_iff_ae_notMem.1 c1).mono fun x hx => P1863.circle_closed (not_not.1 hx)
  have o' : ∀ᵐ x ∂(q'.disk.2.2 : Measure ℂ), x ∈ boundaryCircle := by
    obtain ⟨s, -, c1, -⟩ := g'.circle
    exact (measure_eq_zero_iff_ae_notMem.1 c1).mono fun x hx => not_not.1 hx
  ext T mT
  have mI : MeasurableSet (q.embed '' (T ∩ Metric.closedBall 0 1)) := (mT.inter mC).image_of_continuousOn_injOn q.continuous_embed.continuousOn (E.inj.mono inter_subset_right)
  have key := congrArg (fun μ : Measure Sph => μ (q.embed '' (T ∩ Metric.closedBall 0 1))) Ls
  simp only [Measure.smul_apply, smul_eq_mul] at key
  rw [Measure.map_apply mf mI, lng, lng, Measure.map_apply q'.continuous_embed.measurable (mf mI), Measure.map_apply q.continuous_embed.measurable mI] at key
  rw [Measure.map_apply (P88.measurable_autMap A) mT, Measure.smul_apply, smul_eq_mul]
  refine Eq.trans (measure_congr ?_) (key.trans (congrArg _ (measure_congr ?_)))
  · filter_upwards [o'] with x hx
    have hy := P1863.circle_closed (P88.autMap_circle A hx)
    have hx' := hA x (P1863.circle_closed hx)
    rw [aff_same ha] at hx'
    refine propext ?_
    show autMap A x ∈ T ↔ P1917.aff z a ha (q'.embed x) ∈ q.embed '' (T ∩ Metric.closedBall 0 1)
    rw [hx']
    exact ⟨fun k => ⟨_, ⟨k, hy⟩, rfl⟩, fun ⟨y, hy1, hy2⟩ => (E.inj hy1.2 hy hy2).subst (motive := fun w => w ∈ T) hy1.1⟩
  · filter_upwards [o] with x hx
    exact propext ⟨fun ⟨y, hy1, hy2⟩ => (E.inj hy1.2 hx hy2).subst (motive := fun w => w ∈ T) hy1.1, fun k => ⟨_, ⟨k, hx⟩, rfl⟩⟩

/-- **A piece.** -/
theorem peri_moved (ha : a ≠ 0) {E E' : Data} {n j n' j' : ℕ} (h : Caller E n j) (h' : Caller E' n' j')
    (hD : (K13.caller E'.1 n').node.domain = bk z a (K13.caller E.1 n).node.domain) (hL : RealOff z a S ρ τ E.1.1.2.1 E'.1.1.2.1)
    {𝒢 : Set S04.DiskState} (l : LocalLengths 𝒢) {i i' : ℕ} {ch ch' : PinchDisk S05.D}
    (hi : (K13.branchOf E.1 n j).exploration.offspring i = some ch) (hi' : (K13.branchOf E'.1 n' j').exploration.offspring i' = some ch')
    (g : pulledDisk 2 (K13.quantum E.1 n).disk ch.chart ∈ 𝒢) (g' : pulledDisk 2 (K13.quantum E'.1 n').disk ch'.chart ∈ 𝒢)
    (e : (K13.quantum E'.1 n').embed '' (ch'.chart '' Metric.ball 0 1) = affineSphere z a ⁻¹' ((K13.quantum E.1 n).embed '' (ch.chart '' Metric.ball 0 1)))
    (hF : Disjoint (frontier ((K13.quantum E'.1 n').embed '' (ch'.chart '' Metric.ball 0 1))) (P1899.balls S ρ)) : ch'.perimeter = Real.exp τ * ch.perimeter := by
  obtain ⟨c, J, eB, G⟩ := h.node
  obtain ⟨c', J', eB', G'⟩ := h'.node
  rw [eB] at hi; rw [eB'] at hi'
  let d : MarkedD := (((K13.quantum E.1 n).disk, K13.source E.1 n), K13.target E.1 n j)
  let d' : MarkedD := (((K13.quantum E'.1 n').disk, K13.source E'.1 n'), K13.target E'.1 n' j')
  obtain ⟨a1, a2, a3, a4, x, hx, a6⟩ := P2042.off_node G hi
  obtain ⟨b1, b2, b3, b4, y, hy, b6⟩ := P2042.off_node G' hi'
  have hx1 : x.chart = componentChart (bornRegion d (gm c d J) (rationalPoint i)) := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  have hy1 : y.chart = componentChart (bornRegion d' (gm c' d' J') (rationalPoint i')) := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hy; rfl
  have ec : ch.chart = _ := a6.symm.trans hx1
  have ec' : ch'.chart = _ := b6.symm.trans hy1
  rw [ec] at g; rw [ec'] at g'
  rw [← P104.ball_eq, a2, b2] at e
  rw [← P104.ball_eq, b2] at hF
  have f := h.fits
  have f' : Fits (K13.quantum E'.1 n') (bk z a (K13.caller E.1 n).node.domain) := hD ▸ h'.fits
  have fm := mvC_fits z ha (K13.quantum E.1 n).disk f
  obtain ⟨A, hA⟩ := P231.exists_relative f' fm
  have pm := mvC_pulls z ha (K13.quantum E.1 n).disk f 2 τ (by rw [P231.Q_two]; exact h.chart.2.2)
  have pm' : (K13.quantum E'.1 n').Pulls (Q 2) E'.1.1.2.1 (unitField 2 (K13.quantum E'.1 n').disk) := by rw [P231.Q_two]; exact h'.chart.2.2
  have eV : autMap A '' bornRegion d' (gm c' d' J') (rationalPoint i') = bornRegion d (gm c d J) (rationalPoint i) := by
    have M := P229.fits_emb fm
    refine (M.inj.image_eq_image_iff ?_ (P229.cut_ball a1)).1 ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact mem_closedBall_zero_iff.2 (P88.autMap_le A (mem_closedBall_zero_iff.1 (P229.cut_ball b1 hv)))
    · rw [← image_comp]
      refine (image_congr fun v hv => (hA.2.2 v (P229.cut_ball b1 hv)).symm).trans (e.trans ?_)
      rw [aff_same ha, ← Homeomorph.image_symm, ← image_comp]; rfl
  have key := mass_moved fm f' hA pm pm' (by rw [P231.Q_two]; exact hL) (balls_closed S ρ) (fun p hp hK => by_contra fun k => (P2027.off_or k).elim hp hK)
    (a1.chart G.marks G.sound.fin.fair) (b1.chart G'.marks G'.sound.fin.fair) a1.sub b1.sub eV hF l g g'
  rw [a3, b3, P229.size_mass, P229.size_mass]
  refine (congrArg ENNReal.toReal key).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

end CriticalFK.P2274
#print axioms CriticalFK.P2274.rim_off
#print axioms CriticalFK.P2274.peri_moved
