import CriticalFK.P1864Layer
import CriticalFK.P227FanLayer

/-! P1977, part 1: **the half-layer in one chart, with its labels** (`P1864.chart_full` for the half-layer), and the half-layer of a shifted field. The field of the
domain is given by its reading off the pole only (`Seen`). -/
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

/-- The chart q reads the field T of the domain as k, off the pole. -/
def Seen (q : QuantumChart) {D : Window} (T : Fld D) (k : Fld dWin) : Prop := restrictField (offPole q) k = chg 0 (offPole q) q.coord T

theorem seen_of {q : QuantumChart} {D : Window} (h : Fits q D) {T : Fld D} {k : Fld dWin} (hp : q.Pulls 0 T k) : Seen q T k := by
  have := P231.pulls_off h 0 le_rfl (by rw [P231.Q_nil]; exact hp)
  rwa [S03S2.chg_rest 0 (P231.coord_into h) le_rfl] at this

/-- `P212.trace_push` with labels, read on the disk. -/
theorem disk_half (h1 : U6_1a) {f : ℂ → ℂ} {F : Window} (hf : JordanConformalMap f F) (m : ℝ) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => m * heightGap), ∀ z ∈ IGBlueprint.D,
      (z ∈ (halfLayer dWin m k).trace ↔ f z ∈ (halfLayer F m (P212.pull (P212.conf_back hf) k)).trace) ∧
      layerMean dWin (halfLayer dWin m k) z = layerMean F (halfLayer F m (P212.pull (P212.conf_back hf) k)) (f z) := by
  have hg := heightGap_pos
  have hDd := disk_dirichlet
  have hUd := P212.isDirichlet_of_jordan hf.1
  have hU := P202.admissible_of_dirichlet hUd
  have hF := (h1.2.1 dWin hDd (m * heightGap) _ _ hg hg (by linarith)).1
  have hG := P212.push_map hf (P202.admissible_of_dirichlet hDd) hU hF
  have h := ae_of_ae_map (measurable_id.prodMk hG.1).aemeasurable ((h1.2.1 F hUd (m * heightGap) _ _ hg hg (by linarith)).2 _ hG.2)
  have h2 := h.and (P212.ae_pull (P212.conf hf) hU (P212.map_spec hF).1)
  filter_upwards [P212.ae_pull (P212.conf_back hf) P214.adm_disk h2] with k hk z hz
  rw [P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)] at hk
  obtain ⟨⟨k1, k2⟩, k3⟩ := hk
  have hin := P212.inside_of_valid k3.1
  have hz' : z ∈ points dWin := by rw [P212.pD]; exact hz
  constructor
  · show _ ↔ f z ∈ (twoValued F (m * heightGap) heightGap heightGap _).trace
    refine Iff.trans ?_ (iff_of_eq (congrArg (f z ∈ ·) k1))
    exact (P212.mem_push hf hin (subset_closure hz)).symm
  · show _ = layerMean F (twoValued F (m * heightGap) heightGap heightGap _) (f z)
    exact (P212.mean_push hf hin hz').symm.trans (mean_congr k1 k2 _)

/-- **The half-layer in one chart.** -/
theorem chart_half (h1 : U6_1a) {q : QuantumChart} {D : Window} (h : Tame q D) (m : ℝ) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => m * heightGap), ∀ T : Fld D, Seen q T k → FullIn q D (halfLayer dWin m k) (halfLayer D m T) := by
  obtain ⟨h, hr, ho⟩ := h
  have hg := heightGap_pos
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
    have a2 := two_push (w := w) h1 hFd hf.1.2 (Or.inl h0) (m := m * heightGap) hg hg (by linarith)
    filter_upwards [disk_half h1 hf m, P212.ae_pull (P212.conf_back hf) P214.adm_disk a2] with k b1 b2 T hT z hz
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
    obtain ⟨c1, c2⟩ := b1 z (hoffD hz)
    constructor
    · rw [c1, ← hfz z hz]
      exact (b2.2.1 _).symm
    · rw [c2, ← hfz z hz]
      exact (two_mean b2.2.1 b2.2.2 (hc.2.mapsTo hz)).symm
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
    filter_upwards [disk_half h1 hf m] with k b1 T hT z hz
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek : k = chg 0 dWin q.coord S := by
      rw [← pull_chg (P212.conf hf), hS, P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)]
    have eT : T = S := by
      refine key hT ?_
      conv_lhs => rw [ek]
      exact S03S2.rest_chg 0 (bij_conf (P212.conf hf)) hoffW _
    subst eT
    exact b1 z (hoffD hz)


/-- **The half-layer of the shifted field**, with its labels. -/
theorem shift_half (h1 : U6_1a) {W : Window} (hW : IsDirichletDomain W) (d s : ℝ) :
    ∀ᵐ T ∂gffLaw W (fun _ => d * heightGap), (halfLayer W (d + s) (shift T (s * heightGap))).trace = (halfLayer W d T).trace ∧
      ∀ n, CellIndex W (halfLayer W d T) n → (halfLayer W (d + s) (shift T (s * heightGap))).label n = (halfLayer W d T).label n + s * heightGap := by
  have h0 := P202.heightGap_pos'
  have ha := P202.admissible_of_dirichlet hW
  have hF := (h1.2.1 W hW (d * heightGap) heightGap heightGap h0 h0 (by linarith)).1
  have hu := (h1.2.1 W hW (d * heightGap + s * heightGap) heightGap heightGap h0 h0 (by linarith)).2 _ (P211.up_map ha (s * heightGap) hF).2
  have hG : Measurable fun T : Fld W => P211.upL (s * heightGap) (twoValued W (d * heightGap) heightGap heightGap (shift T (-(s * heightGap)))) :=
    (P211.measurable_upL _).comp (hF.1.comp (P211.meas_shift _))
  have h := ae_of_ae_map (measurable_id.prodMk hG).aemeasurable hu
  rw [← P211.gff_up ha] at h
  filter_upwards [ae_of_ae_map (P211.meas_shift _).aemeasurable h] with T hT
  have h3 := hT.1
  have h4 := hT.2
  simp only [id, P211.shift_back] at h3 h4
  have e : d * heightGap + s * heightGap = (d + s) * heightGap := by ring
  rw [e] at h3 h4
  refine ⟨h3.symm, fun n hn => ?_⟩
  exact (h4 n hn).symm

end CriticalFK.P1977
