import CriticalFK.S11DefsMatching
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N1_1LiftCut

/-! A branch which visits an excursion of the fan twice visits its open part
in between. An interior time of a branch lies in an excursion. -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P222

theorem continuous_run (c : Curve) : Continuous c.run :=
  IGBlueprint.Lib.N17_2Window.continuous_run c

theorem openTrace_part {c : Curve} (hc : c.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) : (c.part u v).openTrace = c.run '' Ioo u v :=
  IGBlueprint.Lib.N15_1.openTrace_part' hc hu huv hv

/-- Values on two branches which agree up to a common point. -/
theorem prefix_run {c d : Curve} {r q x : ℝ} (hr : r ∈ unitInterval) (hq : q ∈ unitInterval)
    (h : c.part 0 r = d.part 0 q) (hx : x ∈ unitInterval) : c.run (r * x) = d.run (q * x) := by
  rw [← IGBlueprint.Lib.N1_1.part_run c hr hx, h, IGBlueprint.Lib.N1_1.part_run d hq hx]

/-- **Two visits.** `d` runs through the excursion `d.part u v`; the branch `c`, which
follows `d` up to every common point, visits the closed excursion at two times. Then it is
in the open excursion at some time between any two outer times. -/
theorem two_visits {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (hcd : ∀ r ∈ unitInterval, ∀ q ∈ unitInterval, c.run r = d.run q →
      c.part 0 r = d.part 0 q)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) {s t r₁ r₂ : ℝ} (hs : 0 ≤ s)
    (h1 : s < r₁) (h2 : r₁ < r₂) (h3 : r₂ < t) (ht : t ≤ 1)
    (hr₁ : c.run r₁ ∈ (d.part u v).trace) (hr₂ : c.run r₂ ∈ (d.part u v).trace) :
    ∃ r ∈ Ioo s t, c.run r ∈ (d.part u v).openTrace := by
  have i1 : r₁ ∈ unitInterval := ⟨by linarith, by linarith⟩
  have i2 : r₂ ∈ unitInterval := ⟨by linarith, by linarith⟩
  have hv0 : 0 < v := hu.trans_lt huv
  have iv : v ∈ unitInterval := ⟨hv0.le, hv⟩
  rw [openTrace_part hd hu huv hv]
  rw [IGBlueprint.Lib.N15_1.trace_part d hu huv.le hv] at hr₁ hr₂
  obtain ⟨x, hx, ex⟩ := hr₁
  obtain ⟨y, hy, ey⟩ := hr₂
  by_cases hx' : x ∈ Ioo u v
  · exact ⟨r₁, ⟨h1, h2.trans h3⟩, x, hx', ex⟩
  by_cases hy' : y ∈ Ioo u v
  · exact ⟨r₂, ⟨h1.trans h2, h3⟩, y, hy', ey⟩
  have hxy : x ≠ y := by
    rintro rfl; exact h2.ne (hc i1 i2 (ex.symm.trans ey))
  have key : ∀ R ∈ Ioo s t, ∀ R' ∈ Ioo s t, c.run R = d.run v → c.run R' = d.run u →
      ∃ r ∈ Ioo s t, c.run r ∈ d.run '' Ioo u v := by
    intro R hR R' hR' eR eR'
    have iR : R ∈ unitInterval := ⟨by linarith [hR.1], by linarith [hR.2]⟩
    have iR' : R' ∈ unitInterval := ⟨by linarith [hR'.1], by linarith [hR'.2]⟩
    have hp := hcd R iR v iv eR
    have hR0 : 0 < R := by linarith [hR.1]
    have a1 : ∀ w ∈ Icc u v, c.run (R * (w / v)) = d.run w := by
      intro w hw
      rw [prefix_run iR iv hp ⟨div_nonneg (hu.trans hw.1) hv0.le, (div_le_one hv0).2 hw.2⟩,
        mul_div_cancel₀ _ hv0.ne']
    have a2 : R * (u / v) = R' := by
      refine hc ⟨mul_nonneg hR0.le (div_nonneg hu hv0.le), ?_⟩ iR'
        ((a1 u (left_mem_Icc.2 huv.le)).trans eR'.symm)
      exact (mul_le_of_le_one_right hR0.le ((div_le_one hv0).2 huv.le)).trans iR.2
    have m1 : u < (u + v) / 2 := by linarith
    have m2 : (u + v) / 2 < v := by linarith
    refine ⟨R * ((u + v) / 2 / v), ⟨?_, ?_⟩, (u + v) / 2, ⟨m1, m2⟩, (a1 _ ⟨m1.le, m2.le⟩).symm⟩
    · refine hR'.1.trans ?_
      rw [← a2]
      exact mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hv0).2 m1) hR0
    · exact (mul_lt_of_lt_one_right hR0 ((div_lt_one hv0).2 m2)).trans hR.2
  have ends : ∀ w ∈ Icc u v, w ∉ Ioo u v → w = u ∨ w = v := by
    intro w hw hn
    by_contra h
    push Not at h
    exact hn ⟨lt_of_le_of_ne hw.1 h.1.symm, lt_of_le_of_ne hw.2 h.2⟩
  have j1 : r₁ ∈ Ioo s t := ⟨h1, h2.trans h3⟩
  have j2 : r₂ ∈ Ioo s t := ⟨h1.trans h2, h3⟩
  rcases ends x hx hx' with rfl | rfl <;> rcases ends y hy hy' with rfl | rfl
  · exact absurd rfl hxy
  · exact key r₂ j2 r₁ j1 ey.symm ex.symm
  · exact key r₁ j1 r₂ j2 ex.symm ey.symm
  · exact absurd rfl hxy

/-- An interior time of a branch lies in a full excursion of the branch. -/
theorem exists_excursion {U : Window} {c : Curve} (hO : IsOpen (onSphere U)) (hc : c.Simple)
    (h0 : c.start ∈ frontier (onSphere U)) (h1 : c.finish ∈ frontier (onSphere U))
    (hcl : c.trace ⊆ closure (onSphere U)) {r : ℝ} (hr : r ∈ unitInterval)
    (hrU : c.run r ∈ onSphere U) :
    ∃ a, S10.InteriorExcursion U c a ∧ c.run r ∈ a.openTrace := by
  have hdis : ∀ x, c.run x ∈ frontier (onSphere U) → c.run x ∉ onSphere U := fun x hx h => by
    rw [hO.frontier_eq] at hx; exact hx.2 h
  have hfc : IsClosed (c.run ⁻¹' frontier (onSphere U)) := isClosed_frontier.preimage (continuous_run c)
  obtain ⟨s, hs, hsm⟩ := (isCompact_Icc.inter_right hfc : IsCompact (Icc 0 r ∩ _)).exists_isGreatest
    ⟨0, left_mem_Icc.2 hr.1, h0⟩
  obtain ⟨t, ht, htm⟩ := (isCompact_Icc.inter_right hfc : IsCompact (Icc r 1 ∩ _)).exists_isLeast
    ⟨1, right_mem_Icc.2 hr.2, h1⟩
  have hsr : s < r := lt_of_le_of_ne hs.1.2 (by rintro rfl; exact hdis _ hs.2 hrU)
  have hrt : r < t := lt_of_le_of_ne ht.1.1 (by rintro rfl; exact hdis _ ht.2 hrU)
  have ho := openTrace_part hc hs.1.1 (hsr.trans hrt) ht.1.2
  refine ⟨c.part s t, ⟨s, t, hs.1.1, hsr.trans hrt, ht.1.2, rfl, ?_, ?_, ?_⟩, ?_⟩
  · rw [IGBlueprint.Lib.N47_3Fin.run_part_zero]; exact hs.2
  · rw [IGBlueprint.Lib.N47_3Fin.run_part_one]; exact ht.2
  · rw [ho]
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    have hx1 : x ∈ unitInterval := ⟨hs.1.1.trans hx.1.le, hx.2.le.trans ht.1.2⟩
    have hf : c.run x ∈ frontier (onSphere U) := by
      rw [hO.frontier_eq]; exact ⟨hcl (mem_image_of_mem _ hx1), hn⟩
    rcases le_total x r with h | h
    · exact absurd (hsm ⟨⟨hx1.1, h⟩, hf⟩) (not_le.2 hx.1)
    · exact absurd (htm ⟨⟨h, hx1.2⟩, hf⟩) (not_le.2 hx.2)
  · rw [ho]; exact ⟨r, ⟨hsr, hrt⟩, rfl⟩

end CriticalFK.P222
