import CriticalFK.P227ChartLayer
import CriticalFK.P201Cells

/-! P1864: **the full layer in one chart, with its labels** (`P227.chart_layer` for the full layer and the means of its cells). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
open scoped ENNReal Classical
namespace CriticalFK.P1864
open S10 S11 P223 P227

/-- The mean of the cell depends on trace and labels of the cells only. -/
theorem mean_congr {V : Window} {A B : Layer} (h : A.trace = B.trace) (hl : ∀ n, CellIndex V A n → A.label n = B.label n) (z : ℂ) :
    layerMean V A z = layerMean V B z := by
  have e : P201.off V A = P201.off V B := by
    ext w; show w ∈ P201.off V A ↔ w ∈ P201.off V B; rw [P201.mem_off, P201.mem_off, h]
  rw [P201.layerMean_eq, P201.layerMean_eq, ← e]
  split_ifs with hz
  · exact hl _ ((P201.cellIndex_iff _ _ _).2 (P201.ix_spec hz).1)
  · rfl

/-- `P212.trace_push` with labels, read on the disk. -/
theorem disk_full (h1 : U6_1a) {f : ℂ → ℂ} {F : Window} (hf : JordanConformalMap f F) (m : ℝ) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => m * heightGap), ∀ z ∈ IGBlueprint.D,
      (z ∈ (fullLayer dWin m k).trace ↔ f z ∈ (fullLayer F m (P212.pull (P212.conf_back hf) k)).trace) ∧
      layerMean dWin (fullLayer dWin m k) z = layerMean F (fullLayer F m (P212.pull (P212.conf_back hf) k)) (f z) := by
  have hg := heightGap_pos
  have hg2 : 0 < 2 * heightGap := by linarith
  have hDd := disk_dirichlet
  have hUd := P212.isDirichlet_of_jordan hf.1
  have hU := P202.admissible_of_dirichlet hUd
  have hF := (h1.2.1 dWin hDd (m * heightGap) _ _ hg2 hg2 (by linarith)).1
  have hG := P212.push_map hf (P202.admissible_of_dirichlet hDd) hU hF
  have h := ae_of_ae_map (measurable_id.prodMk hG.1).aemeasurable ((h1.2.1 F hUd (m * heightGap) _ _ hg2 hg2 (by linarith)).2 _ hG.2)
  have h2 := h.and (P212.ae_pull (P212.conf hf) hU (P212.map_spec hF).1)
  filter_upwards [P212.ae_pull (P212.conf_back hf) P214.adm_disk h2] with k hk z hz
  rw [P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)] at hk
  obtain ⟨⟨k1, k2⟩, k3⟩ := hk
  have hin := P212.inside_of_valid k3.1
  have hz' : z ∈ points dWin := by rw [P212.pD]; exact hz
  constructor
  · show _ ↔ f z ∈ (twoValued F (m * heightGap) (2 * heightGap) (2 * heightGap) _).trace
    refine Iff.trans ?_ (iff_of_eq (congrArg (f z ∈ ·) k1))
    exact (P212.mem_push hf hin (subset_closure hz)).symm
  · show _ = layerMean F (twoValued F (m * heightGap) (2 * heightGap) (2 * heightGap) _) (f z)
    exact (P212.mean_push hf hin hz').symm.trans (mean_congr k1 k2 _)

/-- An inversion. -/
theorem two_mean {w : ℂ} {F : Window} {A B : Layer} (h0 : ∀ z, z ∈ B.trace ↔ inv w z ∈ A.trace)
    (h : ∀ i, CellIndex (dn w F) B i → ∃ j, CellIndex F A j ∧ cell (dn w F) B i = dn w (cell F A j) ∧ B.label i = A.label j)
    {z : ℂ} (hz : z ∈ points (dn w F)) : layerMean (dn w F) B z = layerMean F A (inv w z) := by
  by_cases ht : z ∈ B.trace
  · rw [mean_zero ht, mean_zero ((h0 z).1 ht)]
  · obtain ⟨n, hn⟩ := P202.exists_cell (V := dn w F) (A := B) ⟨hz, ht⟩
    obtain ⟨j, hj, e1, e2⟩ := h n (P202.index_of_mem hn)
    have h2 : inv w z ∈ points (cell F A j) := by rw [e1] at hn; exact hn.2
    rw [P202.layerMean_of_mem hn, P202.layerMean_of_mem h2, e2]

/-- A layer of the disk and a layer of the domain are the same in the chart. -/
def FullIn (q : QuantumChart) (D : Window) (A B : Layer) : Prop :=
  ∀ z ∈ points (offPole q), (z ∈ A.trace ↔ q.coord z ∈ B.trace) ∧ layerMean dWin A z = layerMean D B (q.coord z)

/-- **The full layer in one chart.** -/
theorem chart_full (h1 : U6_1a) {q : QuantumChart} {D : Window} (h : Tame q D) (m : ℝ) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => m * heightGap), ∀ T : Fld D, q.Pulls 0 T k → FullIn q D (fullLayer dWin m k) (fullLayer D m T) := by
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
  have key : ∀ {k : Fld dWin} {T T' : Fld D}, q.Pulls 0 T k →
      restrictField (offPole q) k = chg 0 (offPole q) q.coord T' → T = T' := fun {k T T'} hp e => by
    have := P231.pulls_off h 0 le_rfl (by rw [P231.Q_nil]; exact hp)
    rw [S03S2.chg_rest 0 (P231.coord_into h) le_rfl] at this
    exact chg_inj hc (this.symm.trans e)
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
    have hg2 : 0 < 2 * heightGap := by linarith
    have a2 := two_push (w := w) h1 hFd hf.1.2 (Or.inl h0) (m := m * heightGap) hg2 hg2 (by linarith)
    filter_upwards [disk_full h1 hf m, P212.ae_pull (P212.conf_back hf) P214.adm_disk a2] with k b1 b2 T hT z hz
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
    filter_upwards [disk_full h1 hf m] with k b1 T hT z hz
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek : k = chg 0 dWin q.coord S := by
      rw [← pull_chg (P212.conf hf), hS, P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)]
    have eT : T = S := by
      refine key hT ?_
      conv_lhs => rw [ek]
      exact S03S2.rest_chg 0 (bij_conf (P212.conf hf)) hoffW _
    subst eT
    exact b1 z (hoffD hz)

end CriticalFK.P1864
