import CriticalFK.P1964Inv
import CriticalFK.P38ConformalEquiv
import CriticalFK.P38PlaneCoupling
import CriticalFK.P38ConformalLocal
import CriticalFK.P609Nst
import CriticalFK.P1864LayerAe

/-! P1964: **the nesting tree of the disk and of a tame domain, in a quantum chart** (`corr_ae`): the vertices correspond, and the pole lies inside
or away from every vertex. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
open scoped ENNReal Classical
namespace CriticalFK.P1964
open S10 S11 P223 P227
open P38 (nodeState ActiveNode ConformalCompatible conformalPullWindow)

/-- The vertices of the disk and of the domain correspond. -/
structure Corr (q : QuantumChart) (D : Window) (c : ℝ) (k : Fld dWin) (T : Fld D) : Prop where
  down : ∀ s, ActiveNode dWin c k s → ∃ t, ActiveNode D c T t ∧ t.length = s.length ∧
    points (nodeState D c T t).1 = q.coord '' (points (nodeState dWin c k s).1 ∩ points (offPole q))
  up : ∀ t, ActiveNode D c T t → ∃ s, ActiveNode dWin c k s ∧ s.length = t.length ∧
    points (nodeState D c T t).1 = q.coord '' (points (nodeState dWin c k s).1 ∩ points (offPole q))
  pole : ∀ s, ActiveNode dWin c k s → ∀ z ∈ IGBlueprint.D, q.embed z = pole →
    z ∈ points (nodeState dWin c k s).1 ∨ z ∉ closure (points (nodeState dWin c k s).1)

theorem bounded_of_jordan {F : Window} (h : IsJordanWindow F) : S43.BoundedDisk F := by
  obtain ⟨f, hf, _⟩ := h.1
  exact ⟨⟨f, hf.1⟩, h.2⟩

/-- A conformal map of the disk onto a bounded window. -/
theorem compat_ae (h2 : S43.U6_1a) {F : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f dWin F) (hF : S43.BoundedDisk F) (c : ℝ) :
    ∀ᵐ S ∂gffLaw F (fun _ => c), ∀ s, ActiveNode F c S s →
      ConformalCompatible hf (nodeState F c S s).1 (nodeState F c S s).2 (restrictField (nodeState F c S s).1 S) := by
  refine P38.ae_all_node_properties h2.1 (P38.measurable_conformalCompatible h2.1 hf) (fun V hV c => ?_) hF c
  by_cases hWV : V ≤ F
  · have hD := P38.conformalPullWindow_boundedDisk P609.bdd.2 hf hWV hV
    have hg := heightGap_pos
    filter_upwards [P38.s43_twoValued_conformal_plane h2 hD hV (P38.conformalPullWindow_bijection hf hWV) c
      (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)] with k hk _
    exact hk
  · exact ae_of_all _ fun _ h' => (hWV h').elim

theorem treeReindex_length' (J : List ℕ → ℕ → ℕ) (s : List ℕ) : (P38.treeReindex J s).length = s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [P38.treeReindex, ih]

section
variable {F : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f dWin F) {c : ℝ} {S : Fld F}
  (H : ∀ s, ActiveNode F c S s →
      ConformalCompatible hf (nodeState F c S s).1 (nodeState F c S s).2 (restrictField (nodeState F c S s).1 S))
include H

theorem conf_down (s : List ℕ) (hs : ActiveNode dWin c (distPullback hf S) s) : ∃ t, ActiveNode F c S t ∧ t.length = s.length ∧
    points (nodeState F c S t).1 = f '' points (nodeState dWin c (distPullback hf S) s).1 := by
  obtain ⟨h1, h2⟩ := P38.conformal_tree_states hf H s hs
  refine ⟨_, h1, treeReindex_length' _ _, ?_⟩
  rw [h2]
  exact (P38.conformalPullWindow_image hf (P38.node_domain_subset_root _ _ _ _)).symm

theorem conf_up (t : List ℕ) (ht : ActiveNode F c S t) : ∃ s, ActiveNode dWin c (distPullback hf S) s ∧ s.length = t.length ∧
    points (nodeState F c S t).1 = f '' points (nodeState dWin c (distPullback hf S) s).1 := by
  by_cases h0 : t = []
  · subst h0
    exact ⟨[], trivial, rfl, (hf.2.image_eq).symm⟩
  obtain ⟨s, ⟨hs, hs'⟩, e⟩ := (P38.conformal_tree_bijOn hf H).surjOn ⟨h0, ht⟩
  have h2 := (P38.conformal_tree_states hf H s hs').2
  rw [e] at h2
  refine ⟨s, hs', by rw [← e, treeReindex_length'], ?_⟩
  rw [h2]
  exact (P38.conformalPullWindow_image hf (P38.node_domain_subset_root _ _ _ _)).symm

end

/-- **The trees in one chart.** -/
theorem corr_ae {q : QuantumChart} {D : Window} (h : Tame q D) (c : ℝ) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => c), ∀ T : Fld D, q.Pulls 0 T k → Corr q D c k T := by
  have h1 : U6_1a := P201.U6_1a_new
  have h2 : S43.U6_1a := P201.U6_1a_new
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
    have hFb : S43.BoundedDisk F := bounded_of_jordan hf.1
    have hfz : ∀ z ∈ points (offPole q), inv w (q.coord z) = f z := fun z hz => by
      have h2 := hc.2.mapsTo hz
      have h3 : pt (q.coord z) = q.embed z := by
        have hz' : z ∈ points (offPole q) := hz
        rw [points_offPole, poles_closed] at hz'
        exact Lib.N17_2Chart.pt_value hz'.2
      show _ = value (toPole w (q.embed z))
      rw [← h3, Lib.HydroBdry.toPole_pt (sub_ne_zero.2 h2.1)]; rfl
    filter_upwards [P212.ae_pull (P212.conf_back hf) P214.adm_disk ((compat_ae h2 (P212.conf hf) hFb c).and (ae_loc (w := w) h1 h2 hFb c))]
      with k ⟨b1, b2⟩ T hT
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek' : distPullback (P212.conf hf) S = k := P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf) k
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
    have cd := conf_down (P212.conf hf) b1
    have cu := conf_up (P212.conf hf) b1
    rw [ek'] at cd cu
    have hinj : InjOn f (points dWin) := (P212.conf hf).2.injOn
    have hsub (s : List ℕ) : points (nodeState dWin c k s).1 ⊆ points dWin := P38.node_domain_subset_root _ _ _ _
    -- a vertex of F and its image
    have im {s u : List ℕ} (e : points (nodeState F c S u).1 = f '' points (nodeState dWin c k s).1) :
        points (dn w (nodeState F c S u).1) = q.coord '' (points (nodeState dWin c k s).1 ∩ points (offPole q)) := by
      ext x
      constructor
      · rintro ⟨x1, x2⟩
        obtain ⟨z, hz, rfl⟩ := hc.2.surjOn (show x ∈ points (dn w F) from ⟨x1, P38.node_domain_subset_root _ _ _ _ x2⟩)
        rw [hfz z hz, e] at x2
        obtain ⟨y, hy, hyz⟩ := x2
        rw [hinj (hsub s hy) (hoffW hz) hyz] at hy
        exact ⟨z, ⟨hy, hz⟩, rfl⟩
      · rintro ⟨z, ⟨z1, z2⟩, rfl⟩
        refine ⟨(hc.2.mapsTo z2).1, ?_⟩
        rw [hfz z z2, e]
        exact ⟨z, z1, rfl⟩
    refine ⟨fun s hs => ?_, fun t ht => ?_, fun s hs z hz hzp => ?_⟩
    · obtain ⟨u, u1, u2, u3⟩ := cd s hs
      obtain ⟨t, t1, t2, t3⟩ := down b2 (Or.inl h0) u u1
      exact ⟨t, t1, t2.trans u2, by rw [t3]; exact im u3⟩
    · obtain ⟨u, u1, u2, u3⟩ := up b2 (Or.inl h0) t ht
      obtain ⟨s, s1, s2, s3⟩ := cu u u1
      exact ⟨s, s1, s2.trans u2, by rw [u3]; exact im s3⟩
    · obtain ⟨u, u1, u2, u3⟩ := cd s hs
      have fz : f z = 0 := by
        show value (toPole w (q.embed z)) = 0
        rw [hzp, SphereRiemann.toPole_pole w]; rfl
      have hz' : z ∈ points dWin := by rw [P212.pD]; exact hz
      rcases node_org b2 (Or.inl h0) u u1 with h3 | h3
      · rw [u3] at h3
        obtain ⟨y, hy, hy'⟩ := h3
        rw [hinj (hsub s hy) hz' (hy'.trans fz.symm)] at hy
        exact Or.inl hy
      · refine Or.inr fun hcl => h3 ?_
        have hcont : ContinuousAt f z := ((P212.conf hf).1.differentiableAt (dWin.isOpen.mem_nhds hz')).continuousAt
        rw [u3, ← fz]
        exact hcont.continuousWithinAt.mem_closure_image hcl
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
    have hFb : S43.BoundedDisk D := bounded_of_jordan hf.1
    filter_upwards [P212.ae_pull (P212.conf_back hf) P214.adm_disk (compat_ae h2 (P212.conf hf) hFb c)] with k b1 T hT
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek' : distPullback (P212.conf hf) S = k := P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf) k
    have ek : k = chg 0 dWin q.coord S := by
      rw [← pull_chg (P212.conf hf), hS, P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)]
    have eT : T = S := by
      refine key hT ?_
      conv_lhs => rw [ek]
      exact S03S2.rest_chg 0 (bij_conf (P212.conf hf)) hoffW _
    subst eT
    have cd := conf_down (P212.conf hf) b1
    have cu := conf_up (P212.conf hf) b1
    rw [ek'] at cd cu
    have hall (s : List ℕ) : points (nodeState dWin c k s).1 ∩ points (offPole q) = points (nodeState dWin c k s).1 :=
      inter_eq_left.2 fun z hz => by
        have hz' : z ∈ IGBlueprint.D := by rw [← P212.pD]; exact P38.node_domain_subset_root _ _ _ _ hz
        exact P1864.mem_offPole.2 ⟨hz', fun e => hp ⟨z, hz', e⟩⟩
    refine ⟨fun s hs => ?_, fun t ht => ?_, fun s hs z hz hzp => absurd ⟨z, hz, hzp⟩ hp⟩
    · rw [hall]; exact cd s hs
    · obtain ⟨s, s1, s2, s3⟩ := cu t ht
      exact ⟨s, s1, s2, by rw [hall]; exact s3⟩

end CriticalFK.P1964
