import CriticalFK.P724Collar

/-! P724, part 3: the property "the lengths from the two sides agree near the loop". It speaks of all conformal
collars of the loop at once, so it passes to every subdomain, to every chart and to continuous additions. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P724
open S49 ST3 P626

/-- A conformal collar in `V` with the unit circle on `K`. -/
structure Side (s : ℝ) (V K : Set ℂ) (a : ℂ → ℂ) : Prop where
  radius : 0 ≤ s ∧ s < 1
  hol : DifferentiableOn ℂ a (ring s)
  cont : ContinuousOn a (ring s ∪ S04.boundaryCircle)
  inj : InjOn a (ring s ∪ S04.boundaryCircle)
  maps : MapsTo a (ring s) V
  edge : a '' S04.boundaryCircle = K

theorem Side.of_ring {r s : ℝ} {U V K : Set ℂ} {p : ℂ} {a : ℂ → ℂ} (h : RingChart r U K p a) (hU : U ⊆ V)
    (hrs : r ≤ s) (hs : s < 1) : Side s V K a := by
  have hsub : ring s ⊆ ring r := fun z hz => ⟨hrs.trans_lt hz.1, hz.2⟩
  exact ⟨⟨h.radius.1.trans hrs, hs⟩, h.hol.mono hsub, h.cont.mono (union_subset_union_left _ hsub),
    h.inj.mono (union_subset_union_left _ hsub), fun z hz => hU (h.image ▸ mem_image_of_mem a (hsub hz)), h.edge⟩

theorem Side.conf {s : ℝ} {V K : Set ℂ} {a : ℂ → ℂ} (h : Side s V K a) {W : Window} (hV : V ⊆ points W) :
    Conf a (ringWin s) W := by
  constructor <;> rw [P625.points_ring]
  exacts [h.hol, h.inj.mono subset_union_left, fun z hz => hV (h.maps hz)]

theorem Side.onto {s : ℝ} {V K : Set ℂ} {a : ℂ → ℂ} (h : Side s V K a) : MapsTo a S04.boundaryCircle K :=
  fun _ hz => h.edge ▸ mem_image_of_mem a hz

theorem Side.aem {s : ℝ} {V K : Set ℂ} {a : ℂ → ℂ} (h : Side s V K a) (f : Fld (ringWin s)) :
    AEMeasurable a (circleLen 2 f) :=
  P625.aem_supported P88.meas_circle (P625.length_supported f) (h.cont.mono subset_union_right)

/-- The two lengths of `L` agree in every pair of collars, one from each side, and both exist. -/
def Match {W : Window} (h : Fld W) (L : Loop) : Prop := ∀ (r s : ℝ) (a b : ℂ → ℂ),
  Side r (outside W L) (flat L.trace) a → Side s (points W ∩ inside L) (flat L.trace) b →
    BoundaryGood (chg 2 (ringWin r) a h) ∧ BoundaryGood (chg 2 (ringWin s) b h) ∧
      (circleLen 2 (chg 2 (ringWin r) a h)).map a = (circleLen 2 (chg 2 (ringWin s) b h)).map b

/-! ## Continuous additions -/

theorem side_add {W : Window} {h : Fld W} {s : ℝ} {V K : Set ℂ} {a : ℂ → ℂ} (ha : Side s V K a) (hV : V ⊆ points W)
    (hK : K ⊆ points W) (H : BoundaryGood (chg 2 (ringWin s) a h)) {w : ℂ → ℝ} (hw : ContinuousOn w (points W)) :
    BoundaryGood (chg 2 (ringWin s) a (h + regular W w)) ∧
      (circleLen 2 (chg 2 (ringWin s) a (h + regular W w))).map a =
        ((circleLen 2 (chg 2 (ringWin s) a h)).map a).withDensity fun z => ENNReal.ofReal (Real.exp (w z)) := by
  have hm : MapsTo a (ring s ∪ S04.boundaryCircle) (points W) := by
    rintro z (hz | hz)
    exacts [hV (ha.maps hz), hK (ha.onto hz)]
  refine ⟨?_, chart_length_add ha.radius.2 (ha.conf hV) ha.cont (fun z hz => hK (ha.onto hz)) H hw⟩
  rw [S03S2.chg_add 2 (ha.conf hV) h hw]
  exact (boundaryGood_add ha.radius.2 H (hw.comp ha.cont hm)).1

theorem Match.add {W : Window} {h : Fld W} {L : Loop} (M : Match h L) (hL : flat L.trace ⊆ points W)
    {w : ℂ → ℝ} (hw : ContinuousOn w (points W)) : Match (h + regular W w) L := by
  intro r s a b ha hb
  obtain ⟨h1, h2, h3⟩ := M r s a b ha hb
  obtain ⟨k1, k2⟩ := side_add ha inter_subset_left hL h1 hw
  obtain ⟨l1, l2⟩ := side_add hb inter_subset_left hL h2 hw
  exact ⟨k1, l1, by rw [k2, l2, h3]⟩

theorem Match.add_iff {W : Window} {h : Fld W} {L : Loop} (hL : flat L.trace ⊆ points W)
    {w : ℂ → ℝ} (hw : ContinuousOn w (points W)) : Match (h + regular W w) L ↔ Match h L := by
  refine ⟨fun M => ?_, fun M => M.add hL hw⟩
  have := M.add hL hw.neg
  change Match (h + regular W w + regular W (fun z => -w z)) L at this
  rwa [S03S2.reg_neg (S03S2.loc_cont hw), add_neg_cancel_right] at this

/-! ## Charts -/

theorem map_cancel {V : Set ℂ} (hV : IsOpen V) {φ : ℂ → ℂ} (hc : ContinuousOn φ V) (hi : InjOn φ V)
    {μ ν : Measure ℂ} (hμ : μ Vᶜ = 0) (hν : ν Vᶜ = 0) (he : μ.map φ = ν.map φ) : μ = ν := by
  have key {ρ : Measure ℂ} (hρ : ρ Vᶜ = 0) {B : Set ℂ} (hB : MeasurableSet B) :
      ρ.map φ (φ '' (B ∩ V)) = ρ B := by
    have hm : MeasurableSet (φ '' (B ∩ V)) := (hB.inter hV.measurableSet).image_of_continuousOn_injOn
      (hc.mono inter_subset_right) (hi.mono inter_subset_right)
    rw [Measure.map_apply_of_aemeasurable (P625.aem_supported hV.measurableSet hρ hc) hm,
      ← measure_inter_conull hρ, ← measure_inter_conull (s := B) hρ]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨w, hw, e⟩, hz⟩
      exact ⟨hi hw.2 hz e ▸ hw.1, hz⟩
    · exact fun hz => ⟨mem_image_of_mem φ hz, hz.2⟩
  ext B hB
  rw [← key hμ hB, ← key hν hB, he]

theorem side_push {V W : Window} {φ : ℂ → ℂ} (hφ : Conf φ V W) (h : Fld W) {s : ℝ} {A A' K K' : Set ℂ} {a : ℂ → ℂ}
    (ha : Side s A' K' a) (hA' : A' ⊆ points V) (hK' : K' ⊆ points V) (hA : MapsTo φ A' A) (hK : φ '' K' = K) :
    Side s A K (φ ∘ a) ∧ chg 2 (ringWin s) a (chg 2 V φ h) = chg 2 (ringWin s) (φ ∘ a) h ∧
      ((circleLen 2 (chg 2 (ringWin s) a (chg 2 V φ h))).map a).map φ =
        (circleLen 2 (chg 2 (ringWin s) (φ ∘ a) h)).map (φ ∘ a) ∧
      (circleLen 2 (chg 2 (ringWin s) a (chg 2 V φ h))).map a (points V)ᶜ = 0 := by
  have hm : MapsTo a (ring s ∪ S04.boundaryCircle) (points V) := by
    rintro z (hz | hz)
    exacts [hA' (ha.maps hz), hK' (ha.onto hz)]
  have he := chg_comp 2 hφ (ha.conf hA') h
  have h0 : (circleLen 2 (chg 2 (ringWin s) a (chg 2 V φ h))).map a (points V)ᶜ = 0 := by
    have hV : MeasurableSet (points V) := V.isOpen.measurableSet
    rw [Measure.map_apply_of_aemeasurable (ha.aem _) hV.compl]
    exact measure_mono_null (fun z hz hc => hz (hK' (ha.onto hc))) (P625.length_supported _)
  refine ⟨⟨ha.radius, hφ.diff.comp ha.hol fun z hz => hm (Or.inl hz), hφ.diff.continuousOn.comp ha.cont hm,
    hφ.inj.comp ha.inj hm, fun z hz => hA (ha.maps hz), by rw [image_comp, ha.edge, hK]⟩, he, ?_, h0⟩
  rw [AEMeasurable.map_map_of_aemeasurable
    (P625.aem_supported V.isOpen.measurableSet h0 hφ.diff.continuousOn) (ha.aem _), he]

/-- **The property passes to every chart** which carries the two sides of `L'` into those of `L`. -/
theorem Match.chart {V W : Window} {φ : ℂ → ℂ} (hφ : Conf φ V W) {h : Fld W} {L L' : Loop} (M : Match h L)
    (hL : flat L'.trace ⊆ points V) (ht : φ '' flat L'.trace = flat L.trace)
    (ho : ∀ z ∈ points V, z ∈ flat (outer L') → φ z ∈ flat (outer L))
    (hi : ∀ z ∈ points V, z ∈ inside L' → φ z ∈ inside L) : Match (chg 2 V φ h) L' := by
  intro r s a b ha hb
  obtain ⟨a1, a2, a3, a4⟩ := side_push hφ h ha inter_subset_left hL
    (A := outside W L) (fun z hz => ⟨hφ.maps hz.1, ho z hz.1 hz.2⟩) ht
  obtain ⟨b1, b2, b3, b4⟩ := side_push hφ h hb inter_subset_left hL
    (A := points W ∩ inside L) (fun z hz => ⟨hφ.maps hz.1, hi z hz.1 hz.2⟩) ht
  obtain ⟨h1, h2, h3⟩ := M r s _ _ a1 b1
  refine ⟨a2 ▸ h1, b2 ▸ h2, map_cancel V.isOpen hφ.diff.continuousOn hφ.inj a4 b4 ?_⟩
  rw [a3, b3, h3]

theorem Match.restrict {V W : Window} (hVW : V ≤ W) {h : Fld W} {L : Loop} (M : Match h L)
    (hL : flat L.trace ⊆ points V) : Match (restrictField V h) L := by
  rw [← S03S2.chg_incl 2 hVW]
  exact M.chart (S03S2.conf_incl hVW) hL (image_id _) (fun _ _ h => h) fun _ _ h => h

/-! ## From the plane, and to the disk -/

theorem side_cover {W : Window} {h : Fld W} {V K : Set ℂ} {p : ℂ} {b : ℂ → ℂ} (hb : RingChart 0 V K p b)
    (hinv : ContinuousOn (Function.invFunOn b (ring 0 ∪ S04.boundaryCircle)) (b '' (ring 0 ∪ S04.boundaryCircle)))
    (hV : V ⊆ points W) (hreg : ∀ p' b', RingChart 0 V K p' b' → RegularLength (chg 2 pWin b' h))
    {s : ℝ} {a : ℂ → ℂ} (ha : Side s V K a) :
    BoundaryGood (chg 2 (ringWin s) a h) ∧
      (circleLen 2 (chg 2 (ringWin s) a h)).map a = (circleLen 2 (chg 2 pWin b h)).map b := by
  set A := ring 0 ∪ S04.boundaryCircle with hA
  set χ := fun z => Function.invFunOn b A (a z) with hχ
  have hleft : ∀ w ∈ A, Function.invFunOn b A (b w) = w := fun w hw => hb.inj.leftInvOn_invFunOn hw
  have c1 : ∀ z ∈ ring s, χ z ∈ ring 0 ∧ b (χ z) = a z := fun z hz => by
    obtain ⟨w, hw, e⟩ := hb.image.symm ▸ ha.maps hz
    have : χ z = w := by show Function.invFunOn b A (a z) = w; rw [← e]; exact hleft w (Or.inl hw)
    rw [this]; exact ⟨hw, e⟩
  have c2 : ∀ z ∈ S04.boundaryCircle, χ z ∈ S04.boundaryCircle ∧ b (χ z) = a z := fun z hz => by
    obtain ⟨w, hw, e⟩ := hb.edge.symm ▸ ha.onto hz
    have : χ z = w := by show Function.invFunOn b A (a z) = w; rw [← e]; exact hleft w (Or.inr hw)
    rw [this]; exact ⟨hw, e⟩
  have cA : ∀ z ∈ ring s ∪ S04.boundaryCircle, χ z ∈ A ∧ b (χ z) = a z := fun z hz =>
    hz.elim (fun h => ⟨Or.inl (c1 z h).1, (c1 z h).2⟩) fun h => ⟨Or.inr (c2 z h).1, (c2 z h).2⟩
  have H : P625.Collar s χ := by
    refine ⟨ha.radius, ?_, hinv.comp ha.cont fun z hz => (cA z hz).2 ▸ mem_image_of_mem b (cA z hz).1, ?_,
      fun z hz => (c1 z hz).1, ?_⟩
    · have hd := P613.inverse_hol (P615.isOpen_ring 0) (subset_union_left (t := S04.boundaryCircle)) hb.hol hb.inj
      exact hd.comp ha.hol fun z hz => by rw [hb.image]; exact ha.maps hz
    · intro z hz w hw he
      exact ha.inj hz hw (by rw [← (cA z hz).2, ← (cA w hw).2, he])
    · refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact (c2 z hz).1) fun w hw => ?_
      obtain ⟨z, hz, e⟩ := ha.edge.symm ▸ (hb.edge ▸ mem_image_of_mem b hw : b w ∈ K)
      refine ⟨z, hz, ?_⟩
      show Function.invFunOn b A (a z) = w
      rw [e]; exact hleft w (Or.inr hw)
  have hbc := ringChart_conf hb hV
  set c := -χ (-1) with hc
  have hcn : ‖c‖ = 1 := by rw [hc, norm_neg]; exact H.cut_norm
  have hrot := P612.rotation_conf hcn
  have hK : b c ∈ K := hb.edge ▸ mem_image_of_mem b hcn
  have hm : MapsTo (fun z => c * z) (ring 0) (ring 0) := by
    intro z hz; simpa only [ring, mem_setOf_eq, norm_mul, hcn, one_mul] using hz
  have hm' : MapsTo (fun z => c * z) S04.boundaryCircle S04.boundaryCircle := by
    intro z hz; show ‖c * z‖ = 1; rw [norm_mul, hcn, one_mul]; exact hz
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hcn ▸ one_ne_zero)
  have hci : ‖c⁻¹‖ = 1 := by rw [norm_inv, hcn, inv_one]
  have hturn : RingChart 0 V K (b c) (fun z => b (c * z)) := by
    have hu : MapsTo (fun z => c * z) A A := fun z hz => hz.elim (fun h => Or.inl (hm h)) fun h => Or.inr (hm' h)
    have e1 : (fun z => c * z) '' ring 0 = ring 0 := Subset.antisymm hm.image_subset fun z hz =>
      ⟨c⁻¹ * z, by simpa only [ring, mem_setOf_eq, norm_mul, hci, one_mul] using hz, mul_inv_cancel_left₀ hc0 z⟩
    have e2 : (fun z => c * z) '' S04.boundaryCircle = S04.boundaryCircle := Subset.antisymm hm'.image_subset fun z hz =>
      ⟨c⁻¹ * z, by show ‖c⁻¹ * z‖ = 1; rw [norm_mul, hci, one_mul]; exact hz, mul_inv_cancel_left₀ hc0 z⟩
    refine ⟨hb.radius, hb.hol.comp (by fun_prop) hm, hb.cont.comp (by fun_prop) hu,
      fun z hz w hw e => mul_left_cancel₀ hc0 (hb.inj (hu hz) (hu hw) e), ?_, ?_, by simp⟩
    · conv_rhs => rw [← hb.image, ← e1, image_image]
    · conv_rhs => rw [← hb.edge, ← e2, image_image]
  have r1 := hreg _ _ hb
  have r2 := hreg _ _ hturn
  have e3 : chg 2 pWin (fun z => b (c * z)) h = chg 2 pWin (fun z => c * z) (chg 2 pWin b h) :=
    (chg_comp 2 hbc hrot h).symm
  rw [e3] at r2
  have hp := P612.circle_rotation_push hcn r1.2.1 r2.2.1 r1.2.2.2 r2.2.2.2
  obtain ⟨k1, k2⟩ := collar_cover H r2.1
  rw [hp] at k2
  have e4 : chg 2 (ringWin s) χ (chg 2 pWin b h) = chg 2 (ringWin s) a h := by
    rw [chg_comp 2 hbc H.conf]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) h
    rw [P625.points_ring] at hz
    exact (c1 z hz).2
  rw [e4] at k1 k2
  refine ⟨k1, ?_⟩
  rw [← k2, AEMeasurable.map_map_of_aemeasurable (k2 ▸ P625.aem_supported P88.meas_circle
    (P625.length_supported _) (hb.cont.mono subset_union_right)) (H.length_aem _)]
  refine Measure.map_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P625.length_supported (chg 2 (ringWin s) a h))] with z hz
  exact ((c2 z (not_not.1 hz)).2).symm

theorem inner_inverse {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) {p : ℂ}
    (hpL : p ∈ flat L.trace) : ∃ b, RingChart 0 (inside L) (flat L.trace) p b ∧
      ContinuousOn (Function.invFunOn b (ring 0 ∪ S04.boundaryCircle)) (b '' (ring 0 ∪ S04.boundaryCircle)) := by
  obtain ⟨b, hb, hc, hi⟩ := P612.exists_closed_inner hs hp h0 hpL
  have hsub := P615.edge_sub (r := 0) one_pos
  refine ⟨b, hb, ((P30.continuousOn_inv_compact (P615.isCompact_cring 0) hc hi).mono (image_mono hsub)).congr ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [hb.inj.leftInvOn_invFunOn hz, hi.leftInvOn_invFunOn (hsub hz)]

/-- **From the plane.** -/
theorem match_of_plane {h : Fld deletedPlane} {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) (hi : InnerRegular h L) (ho : PlaneOuterRegular h L) (he : PlaneLengthsEqual h L) :
    Match h L := by
  intro r s a b ha hb
  have h1 : a 1 ∈ flat L.trace := ha.onto (by show ‖(1 : ℂ)‖ = 1; simp)
  obtain ⟨b₀, hb₀, hinv⟩ := inner_inverse hs hp h0 h1
  have hz : pt 0 ∉ L.trace := zero_not_trace h0
  have hsub : L.trace ⊆ pt '' points deletedPlane := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact (hp hx).elim
    | coe z =>
      refine ⟨z, ?_, rfl⟩
      rw [points_deleted]
      intro hz'
      rw [mem_singleton_iff.1 hz'] at hx
      exact hz hx
  have hin : inside L ⊆ points deletedPlane := fun z hz => by rw [points_deleted]; exact hz.2
  have hiL := inverseLoop_simple hs
  have hz' : pt 0 ∉ (inverseLoop L).trace := by
    rw [inverseLoop_trace, mem_invert_image, show Lib.SphereTopology.invertHomeo (pt 0) = pole from
      Lib.SphereTopology.invert_pt_zero]
    exact hp
  have hpL' : (a 1)⁻¹ ∈ flat (inverseLoop L).trace := by
    rw [inverseLoop_flat hp h0]; simpa using h1
  obtain ⟨g, hg⟩ := P615.exists_inner hiL (inverseLoop_pole h0) (inverseLoop_around hs hp h0) hpL'
  have ha₀ := inverse_inner_chart hiL (inverseLoop_pole h0) (inverseLoop_around hs hp h0) hg
  have hII : inverseLoop (inverseLoop L) = L := by
    unfold inverseLoop
    rw [← P38.loop_map_trans]
    convert P38.loop_map_refl L using 2
    ext x
    exact Lib.SphereTopology.invert_invert x
  rw [hII, inv_inv] at ha₀
  obtain ⟨k1, k2⟩ := side_cover ha₀ (P613.inverse_edge_outer (Or.inr rfl) hs hsub h0 ha₀) inter_subset_left
    (fun p' b' h' => ho p' b' h') ha
  obtain ⟨l1, l2⟩ := side_cover hb₀ hinv hin (fun p' b' h' => hi p' b' h')
    (⟨hb.radius, hb.hol, hb.cont, hb.inj, fun z hz => (hb.maps hz).2, hb.edge⟩ : Side s (inside L) _ b)
  exact ⟨k1, l1, by rw [k2, l2]; exact (he _ _ _ ha₀ hb₀).symm⟩

/-- **To the disk.** -/
theorem Match.disk {h : PField} {L : Loop} (M : Match h L) (hin : inside L ⊆ points pWin) : DiskLengthsEqual h L := by
  intro p r a b ha hb n hn
  exact (M _ _ a b (Side.of_ring ha subset_rfl hn (radius_mem n).2)
    (Side.of_ring hb (fun z hz => ⟨hin hz, hz⟩) le_rfl one_pos)).2.2.symm

end CriticalFK.P724
