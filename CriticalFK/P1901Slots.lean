import CriticalFK.P1864LayerAe
import CriticalFK.P231Nodes

/-! P1901: **what holds for almost every field on every tame domain holds for the node of every caller which a tour can visit** (`slots_ae`), for the
lift `liftAtWall` of the wall of the caller. Taken over from the first version of `P1864Slots` (P1864), whose statement was changed later. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
open scoped ENNReal Classical
namespace CriticalFK.P1901
open S10 S11 P223 P227 P1864

/-- A tame domain is a Jordan window or the image of one around 0 under an inversion; and its field is a function of the field on the disk. -/
theorem tame_field {q : QuantumChart} {D : Window} (h : Tame q D) :
    (IsJordanWindow D ∨ ∃ w F, IsJordanWindow F ∧ (0 : ℂ) ∈ points F ∧ D = dn w F) ∧ ∀ c : ℝ, ∀ Q : Fld D → Prop, (∀ᵐ T ∂gffLaw D (fun _ => c), Q T) →
      ∀ᵐ k ∂gffLaw dWin (fun _ => c), ∀ T : Fld D, q.Pulls 0 T k → Q T := by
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
    refine ⟨Or.inr ⟨w, F, hf.1, h0, rfl⟩, fun c Q hQ => ?_⟩
    have hFd := P212.isDirichlet_of_jordan hf.1
    have hfz : ∀ z ∈ points (offPole q), inv w (q.coord z) = f z := fun z hz => by
      have h2 := hc.2.mapsTo hz
      have h3 : pt (q.coord z) = q.embed z := by
        have hz' : z ∈ points (offPole q) := hz
        rw [points_offPole, poles_closed] at hz'
        exact Lib.N17_2Chart.pt_value hz'.2
      show _ = value (toPole w (q.embed z))
      rw [← h3, Lib.HydroBdry.toPole_pt (sub_ne_zero.2 h2.1)]; rfl
    rw [← Ph_law (P202.admissible_of_dirichlet hFd) c] at hQ
    have a2 := ae_of_ae_map (measurable_Ph F).aemeasurable hQ
    filter_upwards [P212.ae_pull (P212.conf_back hf) P214.adm_disk a2] with k b2 T hT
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
    rw [eT]; exact b2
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
    refine ⟨Or.inl hf.1, fun c Q hQ => ?_⟩
    filter_upwards [P212.ae_pull (P212.conf_back hf) P214.adm_disk hQ] with k b2 T hT
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek : k = chg 0 dWin q.coord S := by
      rw [← pull_chg (P212.conf hf), hS, P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)]
    have eT : T = S := by
      refine key hT ?_
      conv_lhs => rw [ek]
      exact S03S2.rest_chg 0 (bij_conf (P212.conf hf)) hoffW _
    rw [eT]; exact b2

theorem tame_dirichlet {q : QuantumChart} {D : Window} (h : Tame q D) : IsDirichletDomain D := by
  rcases (tame_field h).1 with h | ⟨w, F, hF, h0, rfl⟩
  · exact P212.isDirichlet_of_jordan h
  · exact dn_dirichlet (P212.isDirichlet_of_jordan hF) hF.2 (Or.inl h0)

open K13 P1832 P1853

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- The signed field J' of a tour. -/
def signs (r : Tour) : AuxiliaryField := r.2.1.1.1

/-- **Transfer to all visited nodes.** For a property G of a window, a mean and a field of the plane, of which the field in the window counts. -/
theorem slots_ae {G : Window → ℝ → PlaneField → Prop} (mG : MeasurableSet {y : Window × ℝ × PlaneField | G y.1 y.2.1 y.2.2})
    (hGn : ∀ x D, Tame x D → ∀ m : ℝ, ∀ᵐ T ∂gffLaw D (fun _ => m * heightGap), ∀ g : PlaneField, restrictField D g = T → G D m g)
    (hC : S02.CLE4SphereLaw) (h6 : P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → ∀ W, comparisonWalls (signs r) (callerIndex n).1 = some W →
      G (caller r.2.1 n).node.domain (caller r.2.1 n).node.mean (liftAtWall (signs r) W) ∧
      (caller r.2.1 n).node.field = restrictField (caller r.2.1 n).node.domain (liftAtWall (signs r) W) := by
  have h1 : U6_1a := P201.U6_1a_new
  have hb := h6.1
  have hh := h6.2.1
  have hf := P1628.U6_1f_measurability_of hb
  have hg := heightGap_pos
  have := hq.markov
  have := base_standard
  obtain ⟨L, hL, hLg⟩ := exists_liftFamily hb hh hf
  refine ae_all_iff.2 fun n => ?_
  by_cases hk : ∀ b, (slotCaller K13.depth b 0 n).kind ≠ 1
  swap
  · push Not at hk
    obtain ⟨b, hb⟩ := hk
    exact ae_of_all _ fun r hn => absurd hb (met_kind hn b)
  let d : DepthReader := K13.depth
  let f : Input × Data → ComparisonBase := fun r => baseOf r.2
  have mb : Measurable f := alone_measurable.comp measurable_snd
  set P := (Λ ⊗ₘ q).map f with hPdef
  have hPp : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).2 inferInstance
  have hQ : CallerBirthMarginal d P 0 n := birth_of (birth_tour hq n) hk
  have hG0 : ∀ᵐ r ∂(Λ ⊗ₘ q), GoodB L (f r) :=
    (field_ae hC h6 ((ae_goodJ h1 hb hh).and hLg) hΛ hq).mono fun r hr => ⟨fun _ => hr.1, fun _ => hr.2⟩
  have hG : ∀ᵐ b ∂P, GoodB L b := P192.ae_map_push mb hG0
  have hT : ∀ᵐ b ∂P, Present d b 0 n → Tame (b.quantum 0 n) (slotCaller d b 0 n).node.domain :=
    P192.ae_map_push mb ((tame_met hC h6 hΛ hq).mono fun r hr hp => hr n ⟨hp, hk _⟩)
  have hpres : ∀ᵐ b ∂P.restrict {b | Present d b 0 n}, Present d b 0 n := by
    have hm := meas_prs (d := d) h1.1.2 hh hL (0, n)
    have e : {b | Present d b 0 n} =ᵐ[P] {b | Prs d L b (0, n)} := by
      filter_upwards [hG] with b hb
      exact propext (present_iff hb (0, n))
    exact ae_restrict_mem₀ (hm.nullMeasurableSet.congr e.symm)
  let i : ℕ × ℕ := (0, n)
  have mD : Measurable fun b => (rd d L b i).node.domain := meas_dom h1.1.2 hh hL i
  have mm : Measurable fun b => (rd d L b i).node.mean := meas_mean h1.1.2 hh hL i
  let Hf : ComparisonBase → PlaneField := fun b => L (callerIndex n).1 (b.scalar 0)
  have mH : Measurable Hf := (hL _).comp (measurable_scalar 0)
  let A : ℝ → Fld dWin → Set ComparisonBase := fun _ _ => {b | G (rd d L b i).node.domain (rd d L b i).node.mean (Hf b)}
  have hA : MeasurableSet {p : (ℝ × Fld dWin) × ComparisonBase | p.2 ∈ A p.1.1 p.1.2} :=
    ((mD.prodMk (mm.prodMk mH)).comp measurable_snd) mG
  let R : ComparisonBase → Prop := fun b => GoodB L b ∧ Tame (b.quantum 0 n) (slotCaller d b 0 n).node.domain ∧
    (b.quantum 0 n).Pulls 0 (slotCaller d b 0 n).node.field (unitScalar d b 0 n)
  have hR : ∀ᵐ b ∂P, Present d b 0 n → R b := by
    filter_upwards [hG, hT, ae_imp_of_ae_restrict (P231.ae_reading hQ)] with b b1 b2 b3 hp
    exact ⟨b1, b2 hp, (b3 hp).1⟩
  have hfield : ∀ b, GoodB L b → Present d b 0 n → slotCaller d b 0 n = rd d L b i ∧
      (slotCaller d b 0 n).node.field = restrictField (slotCaller d b 0 n).node.domain (Hf b) := fun b hg hp => by
    have e := slot_eq hg ((present_iff hg i).1 hp).1
    have e' : slotCaller d b 0 n = rd d L b i := e
    refine ⟨e', ?_⟩
    rw [e']
    exact (goodNode_model (d := d) h1.1.2 hh hL (b.roots 0) (callerIndex n).1 _ (callerIndex n).2.2).2.2.2.2 (b.scalar 0)
  have key := caller_ae hQ hpres hR hA fun c x => by
    by_cases hx : ∃ D, Tame x D
    · obtain ⟨D, hD⟩ := hx
      have h3 := (tame_field hD).2 _ _ (hGn x D hD (c / heightGap))
      rw [div_mul_cancel₀ _ hg.ne'] at h3
      filter_upwards [h3] with k hk b hRb hp hq hc hu
      obtain ⟨r1, r2, r3⟩ := hRb
      obtain ⟨e1, e2⟩ := hfield b r1 hp
      have hDD : (slotCaller d b 0 n).node.domain = D := by
        refine TopologicalSpace.Opens.ext (Set.ext fun z => ?_)
        rw [hq] at r2
        exact (r2.fits.mem_iff (z := z)).symm.trans hD.fits.mem_iff
      have hm : (slotCaller d b 0 n).node.mean = c / heightGap := by
        rw [← hc]; exact (mul_div_cancel_right₀ _ hg.ne').symm
      show G (rd d L b i).node.domain (rd d L b i).node.mean (Hf b)
      rw [← e1, hm]
      rw [hu, hq] at r3
      revert r3 e2
      generalize (slotCaller d b 0 n).node.field = T
      revert T
      rw [hDD]
      exact fun T hT e2 => hk T hT _ e2.symm
    · refine ae_of_all _ fun k b hRb hp hq hc hu => absurd ⟨(slotCaller d b 0 n).node.domain, ?_⟩ hx
      rw [← hq]; exact hRb.2.1
  filter_upwards [ae_of_ae_map mb.aemeasurable key, hG0] with r b1 b2 hn W hW
  have hp : Present d (f r) 0 n := hn.1
  obtain ⟨e1, e2⟩ := hfield (f r) b2 hp
  have h4 : G (rd d L (f r) i).node.domain (rd d L (f r) i).node.mean (Hf (f r)) := b1 hp
  have e3 : Hf (f r) = liftAtWall (signs r) W := (b2.lift 0 _ W hW).symm
  rw [← e1, e3] at h4
  rw [e3] at e2
  exact ⟨h4, e2⟩

end CriticalFK.P1901
