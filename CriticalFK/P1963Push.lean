import CriticalFK.P1963Chart
import CriticalFK.P1864Layer

/-! P1963, part 3: **the free field of the disk, carried to a side by one tame chart** (`exists_push`): the converse of `P1864.tame_field`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S10 S11 P223 P227

/-- A field T whose coordinate change is k off the pole is read as k. -/
theorem pulls_of {q : QuantumChart} {D : Window} (h : Fits q D) {T : Fld D} {k : Fld dWin}
    (e : restrictField (offPole q) k = chg 0 (offPole q) q.coord T) (hk : ∀ z, NoPointPart k z) : q.Pulls 0 T k := by
  refine ⟨?_, fun z _ => hk z⟩
  have hc := P231.coord_into h
  obtain ⟨P, s1, s2, s3, s4⟩ := Lib.N4_6FieldCompose.pullAdd_rule hc.diff hc.inj hc.maps (hc.corr_cont 0)
  show PullAdd q.coord _ T (restrictField (offPole q) k)
  rw [e]
  refine fun φ => ⟨P φ, s1 φ, fun z hz => s4 φ z hz, ?_⟩
  unfold chg
  rw [s2, corr_nil]
  simp

/-- **One chart carries the free field of the disk to the free field of the side.** -/
theorem exists_push {q : QuantumChart} {D : Window} (h : P227.Tame q D) : ∃ Φ : Fld dWin → Fld D, Measurable Φ ∧
    (∀ c : ℝ, (gffLaw dWin fun _ => c).map Φ = gffLaw D fun _ => c) ∧
    ∀ k, restrictField (offPole q) k = chg 0 (offPole q) q.coord (Φ k) := by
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
  have hdisk : ∀ x ∈ closure disc, ∃ z ∈ cB, pt z = x := fun x hx => by
    rw [N78Ray.closure_disc] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, by rw [cB_eq]; exact hz, rfl⟩
  by_cases hp : pole ∈ q.embed '' IGBlueprint.D
  · obtain ⟨w, hw⟩ := ho hp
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
    refine ⟨fun k => Ph w F (P212.pull (P212.conf_back hf) k), (measurable_Ph F).comp (P212.measurable_pull _), fun c => ?_, fun k => ?_⟩
    · rw [← Ph_law (P202.admissible_of_dirichlet hFd) c, ← P212.pull_law (P212.conf_back hf) P214.adm_disk c]
      exact (Measure.map_map (measurable_Ph F) (P212.measurable_pull _)).symm
    show _ = chg 0 (offPole q) q.coord (Ph w F (P212.pull (P212.conf_back hf) k))
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek : k = chg 0 dWin f S := by
      rw [← pull_chg (P212.conf hf), hS, P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)]
    have cw : Conf (inv w) (dn w F) (pn F) := bij_conf (P223.conf F)
    have cw' : Conf (inv w) (dn w F) F := ⟨cw.diff, cw.inj, fun z hz => pn_le F (cw.maps hz)⟩
    have e1 : Ph w F S = chg 0 (dn w F) (inv w) S := by
      unfold Ph; rw [pull_chg, S03S2.chg_rest 0 cw (pn_le F)]
    rw [e1, chg_comp 0 cw' (bij_conf hc), ek, S03S2.rest_chg 0 (bij_conf (P212.conf hf)) hoffW]
    exact S03S2.chg_congr' 0 (fun z hz => (hfz z hz).symm) _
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
    refine ⟨P212.pull (P212.conf_back hf), P212.measurable_pull _, fun c => P212.pull_law (P212.conf_back hf) P214.adm_disk c, fun k => ?_⟩
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek : k = chg 0 dWin q.coord S := by
      rw [← pull_chg (P212.conf hf), hS, P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)]
    conv_lhs => rw [ek]
    exact S03S2.rest_chg 0 (bij_conf (P212.conf hf)) hoffW _

end CriticalFK.P1963
#print axioms CriticalFK.P1963.exists_push
