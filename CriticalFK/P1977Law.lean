import CriticalFK.P1977Layer
import CriticalFK.P1977Ext

/-! P1977, part 7: **the field which a chart reads as a free field is free** (`seen_law`), hence almost surely the restriction of a field of the plane (`plane_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
open scoped ENNReal Classical
namespace CriticalFK.P1977
open S10 S11 P223 P227 P1864

/-- **The law of the field of the domain.** -/
theorem seen_law {q : QuantumChart} {D : Window} (h : Tame q D) (m : ℝ) : LQGMetric.ZBAdmissible D ∧ ∀ p : Fld D → Prop,
    (∀ᵐ T ∂gffLaw D (fun _ => m), p T) → ∀ᵐ k ∂gffLaw dWin (fun _ => m), ∀ T : Fld D, Seen q T k → p T := by
  obtain ⟨h, hr, ho⟩ := h
  have hc := coord_bij h
  obtain ⟨sc, si⟩ := sphere_embed h.2
  obtain ⟨⟨R, hR, hu⟩, -⟩ := id h
  have hRe : q.embed '' IGBlueprint.D = R := embed_image hu
  have hoffD : ∀ {z : ℂ}, z ∈ points (offPole q) → z ∈ IGBlueprint.D := fun {z} hz => by
    rw [points_offPole] at hz; exact hz.1
  have hoffW : offPole q ≤ dWin := fun z hz => by
    show z ∈ points dWin
    rw [P212.pD]; exact hoffD hz
  -- the reading determines the field
  have key : ∀ {k : Fld dWin} {T T' : Fld D}, Seen q T k →
      restrictField (offPole q) k = chg 0 (offPole q) q.coord T' → T = T' := fun {k T T'} hp e => by
    exact chg_inj hc (hp.symm.trans e)
  have hdisk : ∀ x ∈ closure disc, ∃ z ∈ cB, pt z = x := fun x hx => by
    rw [N78Ray.closure_disc] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, by rw [cB_eq]; exact hz, rfl⟩
  by_cases hp : pole ∈ q.embed '' IGBlueprint.D
  · -- infinity inside: an inversion first
    obtain ⟨w, hw⟩ := ho hp
    let F : Window := ⟨pt ⁻¹' (toPole w '' R), ((toPole w).isOpenMap _ hu.2.1.1).preimage pt_emb.continuous⟩
    have hps : pole ∉ toPole w '' R := by
      rintro ⟨x, hx, e⟩
      rw [← toPole_self w] at e
      rw [← hRe, (toPole w).injective e] at hx
      exact hw (image_mono subset_closure hx)
    have hF : onSphere F = toPole w '' R := by
      ext x
      induction x using OnePoint.rec with
      | infty => exact ⟨fun h => absurd h (P201.pole_onSphere F), fun h => absurd h hps⟩
      | coe z => exact P201.mem_onSphere
    have hn : ∀ x ∈ closure disc, (toPole w ∘ q.sphereMap) x ≠ pole := fun x hx e => by
      obtain ⟨z, hz, rfl⟩ := hdisk x hx
      rw [← toPole_self w] at e
      exact hw ⟨z, hz, (toPole w).injective e⟩
    have hf : JordanConformalMap (localCoord (toPole w ∘ q.sphereMap)) F :=
      jordan_of_sphere (disc_move hu w) ((toPole w).continuous.comp_continuousOn sc)
        ((toPole w).injective.comp_injOn si) hF hn
    set f := localCoord (toPole w ∘ q.sphereMap) with hfd
    have h0 : (0 : ℂ) ∈ points F := by
      show pt 0 ∈ toPole w '' R
      exact ⟨pole, hRe ▸ hp, SphereRiemann.toPole_pole w⟩
    have hDF : D = dn w F := by
      refine TopologicalSpace.Opens.ext ?_
      show points D = points (dn w F)
      ext z
      rw [← toPole_mem, hF, (toPole w).injective.mem_set_image, ← hR]
      rfl
    subst hDF
    have hFd := P212.isDirichlet_of_jordan hf.1
    have hfz : ∀ z ∈ points (offPole q), inv w (q.coord z) = f z := fun z hz => by
      have h2 := hc.2.mapsTo hz
      have h3 : pt (q.coord z) = q.embed z := by
        have hz' : z ∈ points (offPole q) := hz
        rw [points_offPole, poles_closed] at hz'
        exact Lib.N17_2Chart.pt_value hz'.2
      show _ = value (toPole w (q.embed z))
      rw [← h3, Lib.HydroBdry.toPole_pt (sub_ne_zero.2 h2.1)]; rfl
    refine ⟨adm_dn (P202.admissible_of_dirichlet hFd), fun p hp1 => ?_⟩
    filter_upwards [P212.ae_pull (P212.conf_back hf) P214.adm_disk (ae_Ph (P202.admissible_of_dirichlet hFd) hp1)] with k b2 T hT
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek : k = chg 0 dWin f S := by
      rw [← pull_chg (P212.conf hf), hS, P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)]
    have cw : Conf (inv w) (dn w F) (pn F) := bij_conf (P223.conf F)
    have cw' : Conf (inv w) (dn w F) F := ⟨cw.diff, cw.inj, fun z hz => pn_le F (cw.maps hz)⟩
    have eT : T = Ph w F S := by
      refine key hT ?_
      have e1 : Ph w F S = chg 0 (dn w F) (inv w) S := by
        unfold Ph; rw [pull_chg, S03S2.chg_rest 0 cw (pn_le F)]
      rw [e1, chg_comp 0 cw' (bij_conf hc), ek, S03S2.rest_chg 0 (bij_conf (P212.conf hf)) hoffW]
      exact S03S2.chg_congr' 0 (fun z hz => (hfz z hz).symm) _
    subst eT
    exact b2
  · have hn : ∀ x ∈ closure disc, q.sphereMap x ≠ pole := fun x hx e => by
      obtain ⟨z, hz, rfl⟩ := hdisk x hx
      rw [cB_eq, mem_closedBall_zero_iff] at hz
      rcases hz.lt_or_eq with h2 | h2
      · exact hp ⟨z, mem_D.2 h2, e⟩
      · exact hr z h2 e
    have hF : onSphere D = R := by
      ext x
      induction x using OnePoint.rec with
      | infty => exact ⟨fun h => absurd h (P201.pole_onSphere D), fun h => absurd (hRe ▸ h) hp⟩
      | coe z => rw [show ((z : ℂ) : Sph) = pt z from rfl, P201.mem_onSphere, ← hR]; rfl
    have hf : JordanConformalMap q.coord D := jordan_of_sphere hu sc si hF hn
    refine ⟨P202.admissible_of_dirichlet (P212.isDirichlet_of_jordan hf.1), fun p hp1 => ?_⟩
    filter_upwards [P212.ae_pull (P212.conf_back hf) P214.adm_disk hp1] with k b1 T hT
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek : k = chg 0 dWin q.coord S := by
      rw [← pull_chg (P212.conf hf), hS, P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)]
    have eT : T = S := by
      refine key hT ?_
      conv_lhs => rw [ek]
      exact S03S2.rest_chg 0 (bij_conf (P212.conf hf)) hoffW _
    subst eT
    exact b1

/-- **Almost every free field of a domain is the restriction of a field of the plane.** -/
theorem plane_ae {D : Window} (hD : LQGMetric.ZBAdmissible D) (m : ℝ) : ∀ᵐ T ∂gffLaw D (fun _ => m), ∃ H : PlaneField, restrictField D H = T := by
  have := GaussianLQG.UniformLimit.isProbabilityMeasure_normGFFLaw
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have := LQGMetric.standardBorelSpace_distOn D
  have := P202.isProbability_gff hD m
  obtain ⟨H, mH, e⟩ := extends_of GaussianLQG.UniformLimit.isWholePlaneGFF_id_normGFFLaw hD m
  have hr : Measurable (restrictField D : PlaneField → Fld D) := P201.res_meas le_top
  have h1 := (InteractingSLE.nullMeasurableSet_image_of_measurable hr MeasurableSet.univ (gffLaw D fun _ => m)).compl
  show gffLaw D (fun _ => m) {T | ¬∃ H : PlaneField, restrictField D H = T} = 0
  have e2 : {T : Fld D | ¬∃ H : PlaneField, restrictField D H = T} = (restrictField D '' (univ : Set PlaneField))ᶜ := by
    ext T; simp
  rw [e2]
  rw [← e] at h1 ⊢
  have m2 : AEMeasurable (fun ω => restrictField D (H ω)) LQGMetric.normGFFLaw := (hr.comp mH).aemeasurable
  rw [Measure.map_apply₀ m2 h1]
  refine measure_mono_null (fun ω hω => ?_) measure_empty
  exact hω ⟨_, mem_univ _, rfl⟩

end CriticalFK.P1977
