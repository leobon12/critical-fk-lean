import CriticalFK.P613Charts
import CriticalFK.P104Arc
import CriticalFK.P88Fin
import MoT.Pf.S24_L2Aux
import IGBlueprint.Lib.N4_6PositiveReal

/-! P613: a conformal collar preserves the order of the rooted boundary circle. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49

structure Collar (r : ℝ) (f : ℂ → ℂ) : Prop where
  radius : 0 ≤ r ∧ r < 1
  hol : DifferentiableOn ℂ f (ring r)
  cont : ContinuousOn f (ring r ∪ S04.boundaryCircle)
  inj : InjOn f (ring r ∪ S04.boundaryCircle)
  maps : MapsTo f (ring r) (ring 0)
  edge : MapsTo f S04.boundaryCircle S04.boundaryCircle
  root : f 1 = 1

theorem collar_ball {r : ℝ} {z w : ℂ} (hr : r < 1) (hz : ‖z‖ = 1)
    (hw : w ∈ ball z ((1-r)/2)) : r < ‖w‖ := by
  have h := norm_sub_norm_le z w
  rw [hz, norm_sub_rev, ← dist_eq_norm] at h
  have hw' : dist w z < (1-r)/2 := hw
  linarith

theorem collar_reflect {r : ℝ} {f : ℂ → ℂ} (H : Collar r f) {z : ℂ}
    (hz : ‖z‖ = 1) :
    DifferentiableOn ℂ (Pf.S24_L2.refl f) (ball z ((1-r)/2)) := by
  apply Pf.S24_L2.differentiableOn_refl hz
  · exact H.hol.mono fun w hw =>
      ⟨collar_ball H.radius.2 hz hw.2, mem_ball_zero_iff.1 hw.1⟩
  · apply H.cont.mono
    intro w hw
    rcases (mem_closedBall_zero_iff.1 hw.1).lt_or_eq with h | h
    · exact Or.inl ⟨collar_ball H.radius.2 hz hw.2, h⟩
    · exact Or.inr h
  · exact fun w _ hw => H.edge hw
  · intro w hw
    rcases (mem_closedBall_zero_iff.1 hw.1).lt_or_eq with h | h
    · exact norm_pos_iff.1 (H.maps ⟨collar_ball H.radius.2 hz hw.2, h⟩).1
    · exact norm_ne_zero_iff.1 (by rw [H.edge h]; norm_num)

def halfConjugate (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  S04.uncayley (Pf.S24_L2.refl f (S04.cayley z))

theorem halfConjugate_real {f : ℂ → ℂ} (x : ℝ) :
    halfConjugate f x = S04.uncayley (f (S04.cayley x)) := by
  simp only [halfConjugate, Pf.S24_L2.refl, P88.cayley_real, le_refl, ite_true]

theorem collar_half_mono {r : ℝ} {f : ℂ → ℂ} (H : Collar r f) :
    StrictMono (fun x : ℝ => (halfConjugate f x).re) := by
  apply strictMono_of_deriv_pos
  intro x
  let c := S04.cayley (x : ℂ)
  have hc : ‖c‖ = 1 := P88.cayley_real x
  have hcx : c ≠ 1 := P88.cayley_ne_one x
  have hfc : f c ≠ 1 := fun he => hcx
    (H.inj (Or.inr hc) (Or.inr (by show ‖(1 : ℂ)‖ = 1; simp)) (he.trans H.root.symm))
  let d := (1-r)/2
  have hd : 0 < d := by dsimp [d]; linarith [H.radius.2]
  have hF := collar_reflect H hc
  have hcay : DifferentiableAt ℂ S04.cayley (x : ℂ) :=
    QuantumZipper.CA.differentiableAt_cayley
      (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp))
  have hFc : ContinuousAt (Pf.S24_L2.refl f) c :=
    hF.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hd))
  have hFne : Pf.S24_L2.refl f c ≠ 1 := by
    simpa only [Pf.S24_L2.refl, hc, le_refl, ite_true] using hfc
  have hev : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), z + Complex.I ≠ 0 ∧
      S04.cayley z ∈ ball c d ∧ Pf.S24_L2.refl f (S04.cayley z) ≠ 1 := by
    have ha : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), z + Complex.I ≠ 0 :=
      (continuous_id.add continuous_const).continuousAt.eventually_ne
        (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp))
    have hb : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), S04.cayley z ∈ ball c d :=
      hcay.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hd))
    have he : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), Pf.S24_L2.refl f (S04.cayley z) ≠ 1 :=
      (ContinuousAt.comp (f := S04.cayley) (g := Pf.S24_L2.refl f) hFc hcay.continuousAt).eventually_ne hFne
    exact ha.and (hb.and he)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.1 hev
  have hdiff : DifferentiableOn ℂ (halfConjugate f) (ball (x : ℂ) ε) := by
    intro z hz
    have hh := he hz
    exact ((QuantumZipper.CA.differentiableAt_cayleyInv hh.2.2).comp z
      ((hF.differentiableAt (isOpen_ball.mem_nhds hh.2.1)).comp z
        (QuantumZipper.CA.differentiableAt_cayley hh.1))).differentiableWithinAt
  have hupper (z : ℂ) (hz : z ∈ ball (x : ℂ) ε) (him : 0 < z.im) :
      S04.cayley z ∈ ring r :=
    ⟨collar_ball H.radius.2 hc (he hz).2.1,
      P88.mem_disk.1 (P88.conf_cayley.maps him)⟩
  have hread (z : ℂ) (hz : 0 ≤ z.im) :
      halfConjugate f z = S04.uncayley (f (S04.cayley z)) := by
    have hn : ‖S04.cayley z‖ ≤ 1 := by
      rcases hz.lt_or_eq with h | h
      · exact (P88.mem_disk.1 (P88.conf_cayley.maps h)).le
      · have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h.symm])
        rw [ez, P88.cayley_real]
    simp only [halfConjugate, Pf.S24_L2.refl, hn, ite_true]
  obtain ⟨a, ha, hda⟩ := Lib.N4_6PositiveReal.reflected_deriv_positive hε hdiff
    (fun z hz him => by
      rw [hread z him.ge]
      change (QuantumZipper.CA.cayleyInv (f (S04.cayley z))).im = 0
      rw [QuantumZipper.CA.im_cayleyInv]
      have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
      have hu : ‖f (S04.cayley z)‖ = 1 := H.edge (by rw [ez]; exact P88.cayley_real _)
      simp [hu])
    (fun z hz => by
      rw [hread z hz.2.le]
      exact P88.conf_uncayley.maps (P88.mem_disk.2 (H.maps (hupper z hz.1 hz.2)).2))
    (fun z hz w hw hzw => by
      rw [hread z hz.2.le, hread w hw.2.le] at hzw
      have hfz := H.maps (hupper z hz.1 hz.2)
      have hfw := H.maps (hupper w hw.1 hw.2)
      have hfzw := P88.conf_uncayley.inj (P88.mem_disk.2 hfz.2) (P88.mem_disk.2 hfw.2) hzw
      exact P88.conf_cayley.inj hz.2 hw.2
        (H.inj (Or.inl (hupper z hz.1 hz.2)) (Or.inl (hupper w hw.1 hw.2)) hfzw))
  have hdreal := (hdiff.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hε))).hasDerivAt.real_of_complex
  rw [hda, Complex.ofReal_re] at hdreal
  rw [hdreal.deriv]
  exact ha

theorem collar_turn_order {r : ℝ} {f : ℂ → ℂ} (H : Collar r f)
    {z w : ℂ} (hz : z ∈ S04.boundaryCircle) (hw : w ∈ S04.boundaryCircle) :
    S04.turn 1 (f z) < S04.turn 1 (f w) ↔ S04.turn 1 z < S04.turn 1 w := by
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hzero : S04.turn 1 1 = 0 := by simp [S04.turn]
  have hfne {u : ℂ} (hu : u ∈ S04.boundaryCircle) (hne : u ≠ 1) : f u ≠ 1 :=
    fun he => hne (H.inj (Or.inr hu) (Or.inr h1) (he.trans H.root.symm))
  by_cases hz1 : z = 1
  · subst z
    rw [H.root, hzero]
    by_cases hw1 : w = 1
    · simp [hw1, H.root]
    · exact iff_of_true (P104.turn_pos h1 (H.edge hw) (hfne hw hw1)).1
        (P104.turn_pos h1 hw hw1).1
  by_cases hw1 : w = 1
  · subst w
    rw [H.root, hzero]
    exact iff_of_false (not_lt_of_ge (P91.turn_mem 1 (f z)).1)
      (not_lt_of_ge (P91.turn_mem 1 z).1)
  have hread {u : ℂ} (hu : u ∈ S04.boundaryCircle) (hne : u ≠ 1) :
      halfConjugate f ((S04.uncayley u).re : ℝ) = S04.uncayley (f u) := by
    rw [halfConjugate_real]
    have him : (S04.uncayley u).im = 0 := by
      change (QuantumZipper.CA.cayleyInv u).im = 0
      rw [QuantumZipper.CA.im_cayleyInv]
      have hn : ‖u‖ = 1 := hu
      simp [hn]
    have he : ((S04.uncayley u).re : ℂ) = S04.uncayley u :=
      Complex.ext (by simp) (by simp [him])
    rw [he, P88.cayley_uncayley hne]
  rw [← not_le, ← not_le, P104.root_le h1 (H.edge hw) (H.edge hz)
    (hfne hw hw1) (hfne hz hz1), P104.root_le h1 hw hz hw1 hz1]
  change ¬ (S04.uncayley (f w)).re ≤ (S04.uncayley (f z)).re ↔
    ¬ (S04.uncayley w).re ≤ (S04.uncayley z).re
  rw [← hread hw hw1, ← hread hz hz1, (collar_half_mono H).le_iff_le]

#print axioms collar_half_mono
#print axioms collar_turn_order
end CriticalFK.P613
