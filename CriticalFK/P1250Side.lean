import CriticalFK.P1209Chart
import CriticalFK.P1187Mean

/-! P1250: the averaged error of one side in its own chart bounds the error of the
comparison `P25.two_sides` in another chart. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped ENNReal
open QuantumZipper (H)
open InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1250
open P1183 hiding rd
open P25 P25.Disc P1187

/-- A conformal bijection with its inverse. -/
structure Bi (U V : Set ℂ) (m m' : ℂ → ℂ) : Prop where
  oU : IsOpen U
  oV : IsOpen V
  d : DifferentiableOn ℂ m U
  t : MapsTo m U V
  d' : DifferentiableOn ℂ m' V
  t' : MapsTo m' V U
  left : ∀ y ∈ U, m' (m y) = y
  right : ∀ x ∈ V, m (m' x) = x

variable {U V O O' : Set ℂ} {m m' φ f φ' f' : ℂ → ℂ} {z : ℂ}

/-- A cell seen in another chart. -/
theorem cell_push (h : Bi U V m m') (hO : Cell O z φ f) (hOU : O ⊆ U) (hO' : IsOpen O')
    (hOV : O' ⊆ V) (t : MapsTo m O O') (t' : MapsTo m' O' O) :
    Cell O' (m z) (φ ∘ m') (m ∘ f) where
  isOpen := hO'
  dφ := hO.dφ.comp (h.d'.mono hOV) t'
  mφ := hO.mφ.comp t'
  df := (h.d.mono hOU).comp hO.df hO.mf
  mf := t.comp hO.mf
  left := fun x hx => by
    simp only [Function.comp_apply]; rw [h.left _ (hOU (hO.mf hx)), hO.left x hx]
  right := fun y hy => by
    simp only [Function.comp_apply]; rw [hO.right _ (t' hy), h.right _ (hOV hy)]
  zero := by simp only [Function.comp_apply]; rw [hO.zero]

/-- The factor of the conformal radii. -/
theorem cr_push (h : Bi U V m m') {y : ℂ} (hy : y ∈ U) {S : Set ℂ} (hS : IsOpen S) (hyS : y ∈ S)
    (hφ : DifferentiableOn ℂ φ S) :
    0 < ‖deriv m' (m y)‖ ∧ cr (φ ∘ m') (m y) = cr φ y / ‖deriv m' (m y)‖ := by
  have h1 := (h.d.differentiableAt (h.oU.mem_nhds hy)).hasDerivAt
  have h2 := (h.d'.differentiableAt (h.oV.mem_nhds (h.t hy))).hasDerivAt
  have h3 := h2.comp y h1
  have h4 : m' ∘ m =ᶠ[𝓝 y] id := by
    filter_upwards [h.oU.mem_nhds hy] with w hw using h.left w hw
  have h5 : deriv m' (m y) * deriv m y = 1 :=
    (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id y)
  refine ⟨norm_pos_iff.2 (left_ne_zero_of_mul_eq_one h5), ?_⟩
  have h6 : HasDerivAt φ (deriv φ y) (m' (m y)) := by
    rw [h.left y hy]; exact (hφ.differentiableAt (hS.mem_nhds hyS)).hasDerivAt
  have h7 : deriv (φ ∘ m') (m y) = _ := (h6.comp (m y) h2).deriv
  rw [cr, cr, h7, Function.comp_apply, h.left y hy, norm_mul, div_div]

/-- The parts of the error do not depend on the chart. -/
theorem part_push (h : Bi U V m m') (hO : Cell O z φ f) (hV : Cell U z φ' f') (hOU : O ⊆ U)
    (t : MapsTo m O O') {w u : ℂ → ℝ} {y : ℂ} (hw : y ∈ O → w (m y) = u y) (c η T : ℝ) :
    part O φ φ' c η T u y ≤ part O' (φ ∘ m') (φ' ∘ m') c η T w (m y) := by
  by_cases hy : y ∈ O
  swap
  · rw [part, indicator_of_notMem fun h => hy h.1, indicator_of_notMem fun h => hy h.1]; simp
  obtain ⟨h0, e1⟩ := cr_push h (hOU hy) hO.isOpen hy hO.dφ
  obtain ⟨-, e2⟩ := cr_push h (hOU hy) hV.isOpen (hOU hy) hV.dφ
  have key : ∀ a : ℝ, a * cr φ' y ≤ cr φ y →
      a * cr (φ' ∘ m') (m y) ≤ cr (φ ∘ m') (m y) := fun a ha => by
    rw [e1, e2, ← mul_div_assoc]; exact div_le_div_of_nonneg_right ha h0.le
  unfold part
  refine add_le_add ?_ ?_
  · refine indicator_apply_le' (fun k => ?_) fun _ => zero_le
    rw [indicator_of_mem (show m y ∈ O' ∩ {y | (1 - η) * cr (φ' ∘ m') y ≤ cr (φ ∘ m') y} from
      ⟨t hy, key _ k.2⟩), hw hy]
  · refine indicator_apply_le' (fun k => ?_) fun _ => zero_le
    rw [indicator_of_mem (show m y ∈ O' ∩ {y | c * cr (φ' ∘ m') y ≤ cr (φ ∘ m') y} from
      ⟨t hy, key _ k.2⟩), hw hy]

theorem compl_punct (l : ℂ) (A : Window) : H \ up l (punct A) = (H \ up l A) \ {l} := by
  rw [compl_up, compl_up]
  ext x
  constructor
  · exact fun h => ⟨⟨h.1, h.2.1⟩, fun k => h.2.2 (sub_eq_zero.2 k)⟩
  · exact fun h => ⟨h.1.1, h.1.2, fun k => h.2 (sub_eq_zero.1 k)⟩

/-- The missing point changes no variance, hence not the error at another point. -/
theorem errFL_punct (S : Set ℂ) (l : ℂ) (A : Window) (η T : ℝ) (w : ℂ → ℝ) {x : ℂ}
    (hx : x ∈ H \ up l A) (hxl : x ≠ l) :
    errFL η T S (up l A) w x = errFL η T S (up l (punct A)) w x := by
  have hxC : x ∈ H \ up l (punct A) := by rw [compl_punct]; exact ⟨hx, hxl⟩
  have hd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < dist x l :=
    nhdsWithin_le_nhds (Iio_mem_nhds (dist_pos.2 hxl))
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ,
      errF δ hδ η T S (up l A) w x = errF δ hδ η T S (up l (punct A)) w x := by
    filter_upwards [eventually_Fr (up_rel l A).2 hx, eventually_Fr (up_rel l _).2 hxC, hd]
      with δ h1 h2 h3 hδ
    have hl : l ∉ tsupport (bumpTestH δ hδ x) := fun h => by
      have hi : δ < x.im := by have := h1.1; linarith
      have e : (bumpTestH δ hδ x : ℂ → ℝ) = bumpFun x δ := coe_bumpTestH_of_lt hδ hi
      have h' : l ∈ tsupport (bumpTestH δ hδ x : ℂ → ℝ) := h
      rw [e] at h'
      have := mem_closedBall.1 (tsupport_bumpFun_subset hδ h')
      rw [dist_comm] at this
      exact not_lt.2 this h3
    have hc : covJ δ hδ (up l A) x x = covJ δ hδ (up l (punct A)) x x := by
      rw [covJ, covJ, compl_punct]
      exact Lib.N21_2.greenCov_remove_point (up_rel l A).2 l _ _ hl hl
    have hr : rd δ hδ S (up l A) x = rd δ hδ S (up l (punct A)) x := by rw [rd, rd, hc]
    have hs : ∀ a : ℝ, (x ∈ {y | Fr (2 * δ) (up l A) y ∧ rd δ hδ S (up l A) y ≤ a}) ↔
        x ∈ {y | Fr (2 * δ) (up l (punct A)) y ∧ rd δ hδ S (up l (punct A)) y ≤ a} := fun a => by
      show _ ∧ _ ↔ _ ∧ _
      rw [hr]
      exact and_congr_left fun _ => ⟨fun _ => h2, fun _ => h1⟩
    classical
    unfold errF
    simp only [indicator_apply, hs]
  exact liminf_congr ((dn_lim.eventually hev).mono fun n hn => hn (dn_pos n))

/-- **One side.** `A` is the side in the chart of its error, `U` the side in the common
chart, `l` the lift. -/
theorem side_le {l : ℂ} {A A₂ : Window} (hl : Lifts l A) (h : Bi U (points A) m m')
    {U₂ : Set ℂ} (h2 : ∀ y ∈ U, m y ∈ points A₂ ↔ y ∈ U₂) (hO : Cell O z φ f)
    (hOe : O = connectedComponentIn (U ∩ U₂) z) (hV : Cell U z φ' f') {w u : ℂ → ℝ}
    (hw : ∀ y ∈ U ∩ U₂, m y ≠ 0 → w (m y + l) = u y) {η ρ : ℝ} (hρ : ρ < 1) (T : ℝ) :
    ∫⁻ y, dens U φ' ρ y * part O φ φ' (1 / 48) (1 - Real.exp (-η ^ 2)) T u y ≤
      J η T ρ (up l A) (up l (punct (A ⊓ A₂))) (m z + l) w := by
  set S := up l A with hS
  set C := up l (A ⊓ A₂) with hC
  have hOs : O ⊆ U ∩ U₂ := hOe ▸ connectedComponentIn_subset _ _
  have hOU : O ⊆ U := hOs.trans inter_subset_left
  have eS : H \ S = (fun x => x - l) ⁻¹' points A := compl_up_eq hl
  have eC : H \ C = (fun x => x - l) ⁻¹' points (A ⊓ A₂) := compl_up_eq (hl.mono inf_le_left)
  have oS : IsOpen (H \ S) := (up_rel l _).2
  have oC : IsOpen (H \ C) := (up_rel l _).2
  have hSC : S ⊆ C := by rw [hC, up_inf]; exact subset_union_left
  have B : Bi U (H \ S) (fun y => m y + l) (fun x => m' (x - l)) := by
    rw [eS] at oS ⊢
    refine ⟨h.oU, oS, h.d.add_const l, fun y hy => ?_, h.d'.comp (by fun_prop) fun x hx => hx,
      fun x hx => h.t' hx, fun y hy => ?_, fun x hx => ?_⟩
    · have : m y + l - l ∈ points A := by rw [add_sub_cancel_right]; exact h.t hy
      exact this
    · simp only [add_sub_cancel_right]; exact h.left y hy
    · simp only [h.right _ hx, sub_add_cancel]
  set M : ℂ → ℂ := fun y => m y + l with hM
  set M' : ℂ → ℂ := fun x => m' (x - l) with hM'
  have hzU : z ∈ U := hV.mem
  have hzO : z ∈ O := hO.mem
  have tC : MapsTo M (U ∩ U₂) (H \ C) := fun y hy => by
    rw [eC]
    have : m y + l - l ∈ points (A ⊓ A₂) := by
      rw [add_sub_cancel_right]; exact ⟨h.t hy.1, (h2 y hy.1).2 hy.2⟩
    exact this
  have tC' : MapsTo M' (H \ C) (U ∩ U₂) := fun x hx => by
    rw [eC] at hx
    have hx' : x - l ∈ points A ∧ x - l ∈ points A₂ := hx
    refine ⟨h.t' hx'.1, (h2 _ (h.t' hx'.1)).1 ?_⟩
    rw [h.right _ hx'.1]; exact hx'.2
  set O' := connectedComponentIn (H \ C) (M z) with hO'
  have t : MapsTo M O O' := by
    refine mapsTo_iff_image_subset.2 (IsPreconnected.subset_connectedComponentIn ?_
      (mem_image_of_mem _ hzO) (tC.mono_left hOs).image_subset)
    refine IsPreconnected.image ?_ _ (B.d.continuousOn.mono hOU)
    rw [hOe]; exact isPreconnected_connectedComponentIn
  have hO'V : O' ⊆ H \ S :=
    (connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right hSC)
  have t' : MapsTo M' O' O := by
    have : MapsTo M' O' (connectedComponentIn (U ∩ U₂) z) := by
      refine mapsTo_iff_image_subset.2 (IsPreconnected.subset_connectedComponentIn ?_
        ⟨M z, t hzO, B.left z hzU⟩ (tC'.mono_left (connectedComponentIn_subset _ _)).image_subset)
      exact isPreconnected_connectedComponentIn.image _ (B.d'.continuousOn.mono hO'V)
    rwa [← hOe] at this
  have cO : Cell O' (M z) (φ ∘ M') (M ∘ f) :=
    cell_push B hO hOU oC.connectedComponentIn hO'V t t'
  have cV : Cell (H \ S) (M z) (φ' ∘ M') (M ∘ f') :=
    cell_push B hV subset_rfl oS subset_rfl B.t B.t'
  have hconn : connectedComponentIn (H \ S) (M z) = H \ S := by
    refine IsPreconnected.connectedComponentIn ?_ cV.mem
    have e : H \ S = (M ∘ f') '' ball 0 1 := Subset.antisymm
      (fun x hx => ⟨_, cV.mφ hx, cV.right x hx⟩) cV.mf.image_subset
    rw [e]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ cV.df.continuousOn
  have key : ∀ y ∈ U, m y ≠ 0 → part O φ φ' (1 / 48) (1 - Real.exp (-η ^ 2)) T u y ≤
      errFL η T S (up l (punct (A ⊓ A₂))) w (M y) := by
    intro y hy h0
    by_cases hyO : y ∈ O
    swap
    · rw [part, indicator_of_notMem fun h => hyO h.1, indicator_of_notMem fun h => hyO h.1]; simp
    refine (part_push B hO hV hOU t (w := w) (fun k => hw y (hOs k) h0) _ _ _).trans ?_
    rw [← errFL_punct S l (A ⊓ A₂) η T w (tC (hOs hyO)) fun k => h0 (by
      have k' : m y + l = l := k
      exact add_eq_right.1 k')]
    exact part_le oS oC hSC cO (hconn.symm ▸ cV) w (M y)
  have hnull : ∀ᵐ x : ℂ, x ∈ ball (0 : ℂ) ρ → m (f' x) ≠ 0 := by
    have hs : ({x : ℂ | x ∈ ball (0 : ℂ) 1 ∧ m (f' x) = 0}).Subsingleton := by
      rintro x ⟨hx, e⟩ x' ⟨hx', e'⟩
      refine hV.injf hx hx' ?_
      rw [← h.left _ (hV.mf hx), e, ← e', h.left _ (hV.mf hx')]
    refine measure_mono_null (fun x hx => ?_) (hs.measure_zero volume)
    by_contra hc
    exact hx fun h1 h2 => hc ⟨ball_subset_ball hρ.le h1, h2⟩
  have hae : ∀ᵐ y : ℂ, y ≠ M z := by rw [ae_iff]; simp
  calc _ = ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (wt ‖x‖) *
        part O φ φ' (1 / 48) (1 - Real.exp (-η ^ 2)) T u (f' x) :=
        (hV.lintegral_dens hρ.le _).symm
    _ ≤ ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (wt ‖x‖) *
        errFL η T S (up l (punct (A ⊓ A₂))) w ((M ∘ f') x) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 ?_)
        filter_upwards [hnull] with x hx hxb
        exact mul_le_mul_right (key _ (hV.mf (ball_subset_ball hρ.le hxb)) (hx hxb)) _
    _ = ∫⁻ y, dens (H \ S) (φ' ∘ M') ρ y * errFL η T S (up l (punct (A ⊓ A₂))) w y :=
        cV.lintegral_dens hρ.le _
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with y hy
        rw [W_eq oS hconn.symm cV hρ hy]

end CriticalFK.P1250
