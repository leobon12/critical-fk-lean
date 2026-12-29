import CriticalFK.P210Root

/-! P210 (Lemma 6.5): the branch of a root has the properties `Br`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y : Sph} {z : Cvs} {f : SphereMap} {c : Curve} {p : Pocket}

theorem half_pre : IsPreconnected half :=
  (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected.image pt OnePoint.continuous_coe.continuousOn

theorem hWin_nonempty : (H : Set ℂ).Nonempty := ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩

theorem contact_exh (hc : Good c) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hn : c.run t ∉ half) : ∃ r, c.run t = exh r :=
  exists_exh (hc.2.2.2 ⟨t, Ioc_subset_Icc_self ht, rfl⟩) hn fun e =>
    ht.1.ne' (hc.1 (Ioc_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ (e.trans hc.2.1.symm))

/-- The arc of a pocket starts with an excursion. -/
theorem first_exc (hc : Good c) (hp : p.ofChord c) (h0 : 0 < p.first) (h1 : p.last < 1) : ∃ r ∈ Ioc p.first p.last, Exc half c.run p.first r := by
  obtain ⟨c1, c2⟩ := side_contacts hp rfl
  have hoff : c.run p.first ∉ sideShore p.side.opp := by
    obtain ⟨r, e⟩ := contact_exh hc ⟨h0, c1.1.2⟩ (shore_half c1.2)
    have c12 : c.run p.first ∈ sideShore p.side := c1.2
    have h2 := exh_shore.1 (e ▸ c12)
    intro h3
    have h4 := exh_shore.1 (e ▸ h3)
    rw [N6_6.opp_sign] at h4
    have h5 : r = 0 := by
      have h6 : p.side.sign * r = 0 := by linarith
      exact (mul_eq_zero.1 h6).resolve_left (by cases p.side <;> norm_num [Side.sign])
    rw [h5, exh_zero] at e
    exact (hp.2.1.trans_le hp.2.2.1).ne (hc.1 c1.1 ⟨zero_le_one, le_rfl⟩ (e.trans hc.2.2.1.symm))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ((isClosed_closure.isOpen_compl.preimage (N17_2Window.continuous_run c)).mem_nhds hoff)
  obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min hp.2.1 (lt_add_of_pos_right p.first hε))
  have key : ∀ u ∈ Ioc p.first t, c.run u ∈ half := fun u hu => by
    have hu2 : u ∈ Ioo p.first p.last := ⟨hu.1, hu.2.trans_lt (ht2.trans_le (min_le_left _ _))⟩
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨h0.le.trans hu2.1.le, hu2.2.le.trans h1.le⟩
    have h3 : c.run u ∉ sideShore p.side := fun h => disjoint_left.1 (gap_side hc hp rfl) hu2 ⟨huI, h⟩
    have h4 : c.run u ∉ sideShore p.side.opp := hb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hu.1])]
      have := hu.2.trans_lt (ht2.trans_le (min_le_right _ _)); linarith)
    by_contra hn
    obtain ⟨r, e⟩ := contact_exh hc ⟨h0.trans hu2.1, huI.2⟩ hn
    rw [e, exh_shore] at h3 h4
    rw [N6_6.opp_sign] at h4
    push Not at h3 h4
    linarith
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le.trans ht1.le, (ht2.le.trans (min_le_left _ _)).trans h1.le⟩
  obtain ⟨a, b, hab, htab⟩ := exists_exc half_open (N17_2Window.continuous_run c) (by rw [show c.run 0 = pt 0 from hc.2.1]; exact zero_off)
    (by rw [show c.run 1 = pole from hc.2.2.1]; exact pole_off) htI (key t ⟨ht1, le_rfl⟩)
  have ha : a = p.first := by
    refine le_antisymm (not_lt.1 fun hlt => hab.left (key a ⟨hlt, htab.1.le⟩)) (not_lt.1 fun hlt => ?_)
    exact shore_half c1.2 (hab.inside _ ⟨hlt, ht1.trans htab.2⟩)
  refine ⟨b, ⟨ht1.trans htab.2, not_lt.1 fun hlt => ?_⟩, ha ▸ hab⟩
  exact shore_half c2.2 (hab.inside _ ⟨htab.1.trans (ht2.trans_le (min_le_left _ _)), hlt⟩)

/-- The times of the branch. -/
structure Clk (z : Cvs) (f : SphereMap) (φ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn φ (Icc 0 1)
  maps : MapsTo φ (Icc 0 1) (Icc 0 1)
  surj : SurjOn φ (Icc 0 1) (Icc 0 1)
  zero : φ 0 = 0
  one : φ 1 = 1
  run : ∀ u ∈ Icc (0 : ℝ) 1, ((rtc z).map f).run (φ u) = f ((rtc z).run u)

theorem Rt.clk (h : Rt Ω K V g x y z f) : ∃ φ, Clk z f φ := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := h.clock
  exact ⟨φ, h1, h2, h3, h4, h5, h6⟩

theorem Clk.between {φ : ℝ → ℝ} (k : Clk z f φ) {a b t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (φ a) (φ b)) :
    ∃ u ∈ Ioo a b, φ u = t := by
  obtain ⟨u, hu, e⟩ := k.surj ⟨(k.maps ha).1.trans ht.1.le, ht.2.le.trans (k.maps hb).2⟩
  exact ⟨u, ⟨(k.mono.lt_iff_lt ha hu).1 (e ▸ ht.1), (k.mono.lt_iff_lt hu hb).1 (e ▸ ht.2)⟩, e⟩

theorem Clk.proj {φ : ℝ → ℝ} (k : Clk z f φ) (t : ℝ) : ∃ u ∈ Icc (0 : ℝ) 1, ((rtc z).map f).run t = f ((rtc z).run u) ∧ ((rtc z).map f).run (φ u) = ((rtc z).map f).run t := by
  obtain ⟨s, hs, e⟩ := N9_8.run_mem_trace ((rtc z).map f) t
  obtain ⟨u, hu, rfl⟩ := k.surj hs
  exact ⟨u, hu, by rw [← e, k.run u hu], e⟩

theorem Exc.move {φ : ℝ → ℝ} (h : Rt Ω K V g x y z f) (k : Clk z f φ) {a b : ℝ} (e : Exc half (rtc z).run a b) :
    Exc Ω ((rtc z).map f).run (φ a) (φ b) := by
  have hcl : ∀ u ∈ Icc (0 : ℝ) 1, (rtc z).run u ∈ closure half := fun u hu => h.nice.rfit.1.2.2.2 ⟨u, hu, rfl⟩
  have ha := e.icc (t := a) ⟨le_rfl, e.lt.le⟩
  have hb := e.icc (t := b) ⟨e.lt.le, le_rfl⟩
  refine ⟨(k.maps ha).1, k.mono ha hb e.lt, (k.maps hb).2, ?_, ?_, fun t ht => ?_⟩
  · rw [k.run a ha, h.mem_iff (hcl a ha)]; exact e.left
  · rw [k.run b hb, h.mem_iff (hcl b hb)]; exact e.right
  · obtain ⟨u, hu, rfl⟩ := k.between ha hb ht
    rw [k.run u (e.ioo hu), h.mem_iff (hcl u (e.ioo hu))]; exact e.inside u hu

/-- The base in the domain. -/
theorem Rt.bas (h : Rt Ω K V g x y z f) (hp : p.ofChord (rtc z)) {ra rb : ℝ} (ha : (rtc z).run p.first = exh ra) (hb : (rtc z).run p.last = exh rb) :
    Bas Ω g x p.side (f (exh ra)) (f (exh rb)) = f '' p.base := by
  have hb' := fun r => base_exh (r := r) h.nice.rfit.1 hp ha hb
  ext w
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨r, rfl⟩ := h.rim h1 h2 h3
    rw [h.ord, h.ord, mul_add, mul_add] at h4 h5
    exact mem_image_of_mem _ ((hb' r).2 ⟨by linarith, by linarith⟩)
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r, v = exh r := by
      have h1 := side_base hp rfl hv
      refine exists_exh (shore_subset _ h1) (shore_half h1) fun e => disjoint_left.1 hp.2.2.2.2.2.2.1 hv ?_
      rw [e]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, h.nice.rfit.1.2.1⟩
    obtain ⟨h1, h2⟩ := (hb' r).1 hv
    obtain ⟨h3, h4, h5⟩ := h.rim_mem r
    refine ⟨h3, h4, h5, ?_, ?_⟩ <;> rw [h.ord, h.ord, mul_add, mul_add] <;> linarith

theorem Rt.pkt {φ : ℝ → ℝ} (h : Rt Ω K V g x y z f) (k : Clk z f φ) (hp : p.ofChord (rtc z)) :
    Pkt Ω K V g x y ((rtc z).map f).run p.side (φ p.first) (φ p.last) (f '' onSphere p.dom) ∧
      Bas Ω g x p.side (((rtc z).map f).run (φ p.first)) (((rtc z).map f).run (φ p.last)) = f '' p.base := by
  have hf := h.nice.rfit
  have hc := hf.1
  obtain ⟨e0, e1⟩ := ends_ne hc (h.nice.rtouch p.side) hp rfl
  obtain ⟨c1, c2⟩ := side_contacts hp rfl
  obtain ⟨ra, ha⟩ := contact_exh hc ⟨e0, c1.1.2⟩ (shore_half c1.2)
  obtain ⟨rb, hb⟩ := contact_exh hc ⟨e0.trans hp.2.1, c2.1.2⟩ (shore_half c2.2)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hBas : Bas Ω g x p.side (((rtc z).map f).run (φ p.first)) (((rtc z).map f).run (φ p.last)) = f '' p.base := by
    rw [k.run _ c1.1, k.run _ c2.1, ha, hb]; exact h.bas hp ha hb
  have hcl : ∀ u ∈ Icc (0 : ℝ) 1, (rtc z).run u ∈ closure half := fun u hu => hc.2.2.2 ⟨u, hu, rfl⟩
  have hdh : onSphere p.dom ⊆ half := fun w hw => (N6_6Region.dom_in hp hw).1
  have hbh : p.base ⊆ closure half := (side_base hp rfl).trans (shore_subset _)
  have c12 : (rtc z).run p.first ∈ sideShore p.side := c1.2
  have c22 : (rtc z).run p.last ∈ sideShore p.side := c2.2
  have sa := exh_shore.1 (ha ▸ c12)
  have sb := exh_shore.1 (hb ▸ c22)
  have hmiss : ∀ t, ((rtc z).map f).run t ∉ f '' onSphere p.dom := by
    rintro t ⟨w, hw, e⟩
    obtain ⟨u, hu, e', -⟩ := k.proj t
    rw [e', ] at e
    exact (N6_6Region.dom_in hp hw).2 ⟨u, hu, (h.inj (subset_closure (hdh hw)) (hcl u hu) e).symm⟩
  obtain ⟨K₀, hK₀, ⟨m, j, hj, htj, e3⟩, hnear⟩ := cell_near h.nice (n := 0) (i := ()) trivial trivial hp
  have e3' : K₀ = cht z m j '' half := by rw [← e3]; exact (image_id' K₀).symm
  refine ⟨?_, hBas⟩
  constructor
  · rw [← k.zero]; exact k.mono h0I c1.1 e0
  · exact k.mono c1.1 c2.1 hp.2.1
  · rw [← k.one]; exact k.mono c2.1 h1I e1
  · rw [k.run _ c1.1, ha]; exact (h.rim_mem ra).2.1
  · rw [k.run _ c2.1, hb]; exact (h.rim_mem rb).2.1
  · rw [k.run _ c1.1, k.run _ c2.1, ha, hb, h.ord, h.ord, mul_add, mul_add]
    have := contact_mono hc c1.1 c2.1 hp.2.1 ha hb sa sb; linarith
  · rw [k.run _ c2.1, hb, h.ord, mul_add]
    have h2 : p.side.sign * rb ≠ 0 := by
      refine mul_ne_zero (by cases p.side <;> norm_num [Side.sign]) fun e => ?_
      rw [e, exh_zero] at hb
      exact e1.ne (hc.1 c2.1 h1I (hb.trans hc.2.2.1.symm))
    have := lt_of_le_of_ne sb h2; linarith
  · intro t ht hn
    obtain ⟨u, hu, rfl⟩ := k.between c1.1 c2.1 ht
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨c1.1.1.trans hu.1.le, hu.2.le.trans c2.1.2⟩
    rw [k.run u huI] at hn ⊢
    obtain ⟨r, e⟩ := contact_exh hc ⟨e0.trans hu.1, huI.2⟩ fun h' => hn ((h.mem_iff (hcl u huI)).2 h')
    rw [e, h.ord, mul_add]
    have h2 : ¬ p.side.sign * r ≤ 0 := fun h' => disjoint_left.1 (gap_side hc hp rfl) hu ⟨huI, by show (rtc z).run u ∈ sideShore _; rw [e]; exact exh_shore.2 h'⟩
    push Not at h2; linarith
  · exact h.img_open (N6_6Region.dom_region hp).1 hdh
  · exact (N6_6Region.dom_region hp).2.image _ (h.cont.mono (hdh.trans subset_closure))
  · rw [← h.im]; exact image_mono hdh
  · exact hmiss
  · rw [hBas, h.img_cl (hdh.trans subset_closure)]
    rintro _ ⟨w, hw, rfl⟩
    rcases N6_6Region.closed_cases hp hw with h1 | h1 | ⟨t, ht, rfl⟩
    · exact Or.inl (Or.inl ⟨w, h1, rfl⟩)
    · exact Or.inl (Or.inr ⟨w, h1, rfl⟩)
    · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨c1.1.1.trans ht.1, ht.2.trans c2.1.2⟩
      exact Or.inr ⟨φ t, ⟨k.mono.monotoneOn c1.1 htI ht.1, k.mono.monotoneOn htI c2.1 ht.2⟩, k.run t htI⟩
  · rw [h.img_cl (hdh.trans subset_closure)]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := k.surj ⟨(k.maps c1.1).1.trans ht.1, ht.2.trans (k.maps c2.1).2⟩
    rw [k.run u hu]
    exact mem_image_of_mem _ ((N6_6Region.run_mem hp hc.1 hu).2 ⟨(k.mono.le_iff_le c1.1 hu).1 ht.1, (k.mono.le_iff_le hu c2.1).1 ht.2⟩)
  · rw [hBas, h.img_cl (hdh.trans subset_closure)]; exact image_mono (N6_6Region.base_closure hp)
  · rw [hBas]
    exact ⟨_, _, ⟨_, ⟨p.side.sign, by show 0 < p.side.sign * p.side.sign; rw [N6_6.sign_mul_self]; exact one_pos, rfl⟩, rfl⟩, rfl⟩
  · rw [hBas]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨r, -, rfl⟩ := hp.2.2.2.2.2.1 hv
    obtain ⟨U, hU, hxU, hsub⟩ := N6_6Region.half_near (N6_6Region.dom_region hp).1 (N6_6Region.dom_closed hp)
      (disjoint_left.1 hp.2.2.2.2.2.2.1 hv) (N6_6Region.base_closure hp hv) hdh
    obtain ⟨N, hN, h1, h2⟩ := h.push hU (hbh hv) hxU
    refine ⟨N, hN, h1, ?_⟩
    rintro w ⟨hwN, hw⟩
    rw [← h.im] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨u, hsub ⟨h2 u (subset_closure hu) hwN, hu⟩, rfl⟩
  · rw [hBas]
    rintro t ⟨v, hv, e⟩
    obtain ⟨u, hu, e', -⟩ := k.proj t
    rw [e'] at e
    exact disjoint_left.1 hp.2.2.2.2.2.2.1 hv ⟨u, hu, (h.inj (hbh hv) (hcl u hu) e).symm⟩
  · rw [hBas, h.img_cl hbh]
    rintro t ht ⟨v, hv, e⟩
    obtain ⟨u, hu, rfl⟩ := k.between c1.1 c2.1 ht
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨c1.1.1.trans hu.1.le, hu.2.le.trans c2.1.2⟩
    rw [k.run u huI] at e
    have h1 : v ∈ sideShore p.side := closure_minimal (side_base hp rfl) isClosed_closure hv
    exact disjoint_left.1 (gap_side hc hp rfl) hu ⟨huI, by show (rtc z).run u ∈ sideShore _; rw [← h.inj (shore_subset _ h1) (hcl u huI) e]; exact h1⟩
  · obtain ⟨r, hr, he⟩ := first_exc hc hp e0 e1
    have hrI := he.icc (t := r) ⟨he.lt.le, le_rfl⟩
    exact ⟨φ r, ⟨k.mono c1.1 hrI hr.1, k.mono.monotoneOn hrI c2.1 hr.2⟩, he.move h k⟩
  · refine ⟨f '' K₀, image_mono hK₀, ?_, ?_, ?_, ?_, fun t ht => ?_⟩
    · rw [← h.cells, e3']; exact image_mono (cell_sph h.nice hj htj)
    · rw [e3']; exact ((hWin_nonempty.image _).image _).image _
    · rw [e3']
      have h1 := half_pre.image _ ((h.nice.cht hj).cont.mono subset_closure)
      exact h1.image _ (h.cont.mono (e3' ▸ hK₀.trans (hdh.trans subset_closure)))
    · rintro _ ⟨w, hw, rfl⟩
      rw [e3'] at hw
      obtain ⟨u, hu, rfl⟩ := cell_sph h.nice hj htj hw
      rw [h.val u hu, cell_val h.nice hj htj hw]
    · obtain ⟨u, hu, rfl⟩ := k.between c1.1 c2.1 ht
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨c1.1.1.trans hu.1.le, hu.2.le.trans c2.1.2⟩
      obtain ⟨N, hN, h1, h2⟩ := hnear u hu
      obtain ⟨N', hN', h3, h4⟩ := h.push hN (hcl u huI) h1
      refine ⟨N', hN', by rw [k.run u huI]; exact h3, ?_⟩
      rintro _ ⟨hw, w, hwd, rfl⟩
      exact ⟨w, h2 ⟨h4 w (subset_closure (hdh hwd)) hw, hwd⟩, rfl⟩

/-- **The branch of a root.** -/
theorem Rt.br (h : Rt Ω K V g x y z f) : Br Ω K V g x y ((rtc z).map f).run := by
  obtain ⟨φ, k⟩ := h.clk
  have hf := h.nice.rfit
  have hc := hf.1
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcl : ∀ u ∈ Icc (0 : ℝ) 1, (rtc z).run u ∈ closure half := fun u hu => hc.2.2.2 ⟨u, hu, rfl⟩
  have hcls : pt '' cls z ⊆ half := image_mono (cls_sub h.nice.thin.1)
  constructor
  · exact h.opn
  · rw [← h.im]
    exact half_pre.image _ (h.cont.mono subset_closure)
  · exact N17_2Window.continuous_run _
  · intro a ha b hb e
    obtain ⟨u, hu, rfl⟩ := k.surj ha
    obtain ⟨v, hv, rfl⟩ := k.surj hb
    rw [k.run u hu, k.run v hv] at e
    rw [hc.1 hu hv (h.inj (hcl u hu) (hcl v hv) e)]
  · intro t
    obtain ⟨u, hu, -, e⟩ := k.proj t
    exact ⟨φ u, k.maps hu, e⟩
  · have := k.run 0 h0I
    rw [k.zero] at this
    rw [this, show (rtc z).run 0 = pt 0 from hc.2.1, h.zero]
  · have := k.run 1 h1I
    rw [k.one] at this
    rw [this, show (rtc z).run 1 = pole from hc.2.2.1, h.pol]
  · intro t
    obtain ⟨u, hu, e, -⟩ := k.proj t
    rw [e, ← h.im_cl]; exact mem_image_of_mem _ (hcl u hu)
  · intro t ht
    obtain ⟨u, hu, e, -⟩ := k.proj t
    rw [e, ← h.cells] at ht
    obtain ⟨w, hw, e'⟩ := ht
    have h1 : w = (rtc z).run u := h.inj (subset_closure (hcls hw)) (hcl u hu) e'
    refine disjoint_left.1 (curve_off h.nice (n := 0) (i := ()) trivial trivial) ⟨w, ⟨hcls hw, u, hu, h1.symm⟩, rfl⟩ hw
  · rw [← h.zero, h.mem_iff N17_2Chart.pt_zero_mem]; exact zero_off
  · rw [← h.pol, h.mem_iff N17_2Chart.pole_mem]; exact pole_off
  · intro w h1 h2 h3 v h4 h5 h6 e
    obtain ⟨r, rfl⟩ := h.rim h1 h2 h3
    obtain ⟨r', rfl⟩ := h.rim h4 h5 h6
    rw [h.ord, h.ord] at e
    rw [add_right_cancel e]
  · intro a b ha hab hb
    obtain ⟨a', ha', rfl⟩ := k.surj ⟨ha, hab.le.trans hb⟩
    obtain ⟨b', hb', rfl⟩ := k.surj ⟨ha.trans hab.le, hb⟩
    obtain ⟨t, ht, hin⟩ := inside_time hc h.nice.rslim ha'.1 ((k.mono.lt_iff_lt ha' hb').1 hab) hb'.2
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ha'.1.trans ht.1.le, ht.2.le.trans hb'.2⟩
    exact ⟨φ t, ⟨k.mono ha' htI ht.1, k.mono htI hb' ht.2⟩, by rw [k.run t htI, h.mem_iff (hcl t htI)]; exact hin⟩
  · intro s t u ht htu hu h1 h2 h3 h4
    obtain ⟨t', ht', rfl⟩ := k.surj ⟨ht.le, htu.le.trans hu⟩
    obtain ⟨u', hu', rfl⟩ := k.surj ⟨ht.le.trans htu.le, hu⟩
    have htu' := (k.mono.lt_iff_lt ht' hu').1 htu
    have ht0 : 0 < t' := (k.mono.lt_iff_lt h0I ht').1 (by rwa [k.zero])
    rw [k.run _ ht'] at h1 h3 ⊢
    rw [k.run _ hu'] at h2 h4 ⊢
    rw [h.mem_iff (hcl _ ht')] at h1
    rw [h.mem_iff (hcl _ hu')] at h2
    obtain ⟨r, e⟩ := contact_exh hc ⟨ht0, ht'.2⟩ h1
    obtain ⟨r', e'⟩ := contact_exh hc ⟨ht0.trans htu', hu'.2⟩ h2
    rw [e, h.ord, mul_add] at h3 ⊢
    rw [e', h.ord, mul_add] at h4 ⊢
    have := contact_mono hc ht' hu' htu' e e' (by linarith) (by linarith)
    linarith
  · intro s t ht hin
    obtain ⟨u, hu, rfl⟩ := k.surj (Ioo_subset_Icc_self ht)
    rw [k.run u hu, h.mem_iff (hcl u hu)] at hin
    obtain ⟨p, hp, hs, hup⟩ := interval_exists (side := s) hc hu fun h' => shore_half h'.2 hin
    obtain ⟨c1, c2⟩ := side_contacts hp rfl
    subst hs
    exact ⟨_, _, _, (h.pkt k hp).1, k.mono c1.1 hu hup.1, k.mono hu c2.1 hup.2⟩
  · intro S hS hSn hSΩ hmiss
    obtain ⟨T, hT, hTc, rfl⟩ := h.pull_conn hS hSΩ
    obtain ⟨p, hp, hTp⟩ := in_pocket hf hTc (image_nonempty.1 hSn) hT (disjoint_left.2 fun w hw => by
      rintro ⟨u, hu, rfl⟩
      exact hmiss (φ u) (by rw [k.run u hu]; exact mem_image_of_mem _ hw))
    obtain ⟨h1, h2⟩ := h.pkt k hp
    exact ⟨_, _, _, _, h1, by rw [h2, ← image_union]; exact image_mono hTp⟩
  · rintro S hS hSΩ hSK ⟨t, ht⟩
    obtain ⟨T, hT, hTc, rfl⟩ := h.pull_conn hS (hSΩ.trans subset_closure)
    have hTh : T ⊆ half := fun w hw => (h.mem_iff (hT hw)).1 (hSΩ (mem_image_of_mem _ hw))
    obtain ⟨u, hu, e, -⟩ := k.proj t
    have h1 := on_curve h.nice (n := 0) (i := ()) trivial trivial hTc hTh (disjoint_left.2 (by
      rintro _ ⟨w, hw, rfl⟩ hwK
      exact disjoint_left.1 hSK (mem_image_of_mem f hw) (h.cells ▸ mem_image_of_mem f hwK))) (by
      rw [e] at ht
      obtain ⟨w, hw, e'⟩ := ht
      exact ⟨w, hw, u, hu, (h.inj (hT hw) (hcl u hu) e').symm⟩)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := h1 hw
    exact ⟨φ v, k.maps hv, k.run v hv⟩

end CriticalFK.P210
