import CriticalFK.P77Critical
import CriticalFK.F03CriticalMoments

/-! U3.endpoint and E3.5. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P77
open S03

lemma gap_abs : |cStar*(1-π/2)| < cStar := by
  have h := cStar_pos
  rw [abs_lt]
  constructor <;> nlinarith [pi_gt_three, pi_lt_four]

/-- U3.endpoint. The Hilbert setup supplies the actual cut and its moments;
finiteness at the critical fugacity gives the critical moment extension. -/
theorem U3_endpoint_of (h1 : CriticalFK.S03.U3_hilbertSetup)
    (h2 : CriticalFK.S03.U3_criticalDisk) : CriticalFK.S03.U3_endpoint := by
  have hA {x : ℝ} (hx : 0 < x) (hxX : x < X) : Actual x :=
    actual (resolvent_of_setup h1) hx hxX
  have hseq (u : ℕ → ℝ) (hu : ∀ n, 0 < u n ∧ u n < X) (hl : Tendsto u atTop (𝓝 X)) :=
    F03.critical_cut_limit (A := fun n => A (u n)) (B := fun n => betaSq (u n))
      (c := fun n => c (u n)) (fun n => (hA (hu n).1 (hu n).2).A_pos)
      (fun n => (hA (hu n).1 (hu n).2).lt) (fun n => c_pos (hu n).1)
      (fun n => (hA (hu n).1 (hu n).2).mean) (fun n => (hA (hu n).1 (hu n).2).norm)
      (c_tendsto hl)
  have halpha : Tendsto (fun x => alpha x (spectralCut x)) (𝓝[<] X) (𝓝 0) := by
    apply left_limit
    intro u hu hl
    simpa only [(hA (hu _).1 (hu _).2).alpha_eq] using (hseq u hu hl).1
  have hbeta : Tendsto (fun x => beta x (spectralCut x)) (𝓝[<] X) (𝓝 (π*cStar/2)) := by
    apply left_limit
    intro u hu hl
    simpa only [(hA (hu _).1 (hu _).2).beta_eq] using (hseq u hu hl).2.1
  have hc : Tendsto c (𝓝[<] X) (𝓝 cStar) := left_limit fun u _ hl => c_tendsto hl
  have hright : Tendsto (fun x => (spectralCut x).right) (𝓝[<] X) (𝓝 cStar) := by
    simpa only [alpha, sub_sub_cancel, sub_zero] using hc.sub halpha
  have hleft : Tendsto (fun x => (spectralCut x).left) (𝓝[<] X) (𝓝 (cStar*(1-π/2))) := by
    have he : cStar-π*cStar/2 = cStar*(1-π/2) := by ring
    simpa only [beta, sub_sub_cancel, he] using hc.sub hbeta
  refine ⟨fun a b q R hD hm => normalization hD hm, ?_, halpha, hbeta, hright, hleft,
    ?_, ?_, gap_abs⟩
  · intro x hx hxX
    have ha := hA hx hxX
    exact ⟨ha.norm, F03.moment_two ha.A_pos.le ha.lt.le⟩
  · obtain ⟨m, hm₁, hm₂⟩ := exists_between gap_abs
    have hev : ∀ᶠ x in 𝓝[<] X, |(spectralCut x).left| < m :=
      hleft.abs.eventually (eventually_lt_nhds hm₁)
    obtain ⟨y, hy, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' X_pos).mp hev
    refine ⟨1-m/cStar, max y (X/2), ?_, ?_, ?_, ?_⟩
    · have := (div_lt_one cStar_pos).mpr hm₂
      linarith
    · exact lt_max_of_lt_right (half_pos X_pos)
    · exact max_lt hy (half_lt_self X_pos)
    · intro x hx
      have h := hs ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩
      have he : (1-(1-m/cStar))*cStar = m := by
        rw [sub_sub_cancel, div_mul_cancel₀ m cStar_pos.ne']
      rw [he]
      exact le_of_lt h
  · intro p
    obtain ⟨u, _, hu, hl⟩ := exists_seq_strictMono_tendsto' X_pos
    have hF := F_tendsto (h2.1 p).2.1 hu hl
    have hG := F03.critical_moment_limit (A := fun n => A (u n))
      (B := fun n => betaSq (u n)) (c := fun n => c (u n))
      (fun n => (hA (hu n).1 (hu n).2).A_pos)
      (fun n => (hA (hu n).1 (hu n).2).lt) (fun n => c_pos (hu n).1)
      (fun n => (hA (hu n).1 (hu n).2).mean) (fun n => (hA (hu n).1 (hu n).2).norm)
      (c_tendsto hl) p
    simp only [← (hA (hu _).1 (hu _).2).moments p] at hG
    exact tendsto_nhds_unique hF hG

/-- The deterministic converse in E3.5. -/
theorem elliptic_converse {s b q : ℝ} (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b)
    (hq : 0 < q) (hbq : b = q/F03.Jplus s)
    (he : 1-8/q^2 = s*(F03.Jminus s/F03.Jplus s)^2) :
    F03.moment (s*b^2) (b^2) 1 = q ∧
      F03.densityMass (s*b^2) (b^2) (F03.inversionDensity (s*b^2) (b^2)) = 1 := by
  have hb2 : 0 < b^2 := sq_pos_of_pos hb
  have hA : 0 < s*b^2 := mul_pos hs hb2
  have hAB : s*b^2 < b^2 := by nlinarith
  have hp : F03.Jplus s ≠ 0 := by
    intro h
    rw [h, div_zero] at hbq
    exact hb.ne' hbq
  have hbp : b*F03.Jplus s = q := by rw [hbq, div_mul_cancel₀ q hp]
  obtain ⟨hm, hi⟩ := F03.scaled_moments hA hAB
  rw [sqrt_sq hb.le, mul_div_cancel_right₀ s hb2.ne'] at hm hi
  have hmean : F03.moment (s*b^2) (b^2) 1 = q := hm.trans hbp
  refine ⟨hmean, (F03.explicit_normalization_iff hA hAB hmean).mpr ?_⟩
  have h1 : s*b^2*b^2*(F03.Jminus s/b)^2 = s*(F03.Jminus s/F03.Jplus s)^2*q^2 := by
    rw [← hbp]
    field_simp
  rw [hi, h1, ← he]
  field_simp
  ring

/-- E3.5 from the one-cut resolvent. -/
theorem elliptic_of_resolvent (h : CriticalFK.S03.U3_resolvent) : CriticalFK.S03.E3_5 := by
  refine ⟨?_, fun s b q hs hs1 hb hq hbq he => elliptic_converse hs hs1 hb hq hbq he⟩
  intro x hx hxX
  have ha := actual h hx hxX
  have hB := ha.A_pos.trans ha.lt
  obtain ⟨h1, h2⟩ := F03.elliptic_equations ha.A_pos ha.lt (c_pos hx) ha.mean ha.norm
  rw [eight_div_c_sq hx] at h2
  exact ⟨div_pos ha.A_pos hB, (div_lt_one hB).mpr ha.lt, ha.beta_eq.trans h1, h2⟩

/-- E3.5 from its listed predecessor. -/
theorem E3_5_of (h1 : CriticalFK.S03.U3_endpoint) : CriticalFK.S03.E3_5 :=
  elliptic_of_resolvent (resolvent_of_endpoint h1)

/-- The same statement directly from the Hilbert setup. -/
theorem E3_5_of_hilbertSetup (h1 : CriticalFK.S03.U3_hilbertSetup) : CriticalFK.S03.E3_5 :=
  elliptic_of_resolvent (resolvent_of_setup h1)

end CriticalFK.P77
