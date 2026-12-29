import CriticalFK.P2023Plan
import CriticalFK.P2216Arc

/-! P2216: **a common arc has one length** (`P2023.Gap3`). Near a point where two curves agree, each side of the second one is a side of the first one (`side_match`); there the lengths agree (`near`); countably many such places cover the
arc without the ends (`arcs_eq`); the similarity and the constant are moved into the charts (`moved`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2216
open S11 S04 P223
open P2085 (lng lng_atom)
open P2023 (TwoSided arcOf)
open P701 (affineSphere)
open P1897 (bk af mvC mvC_fits mvC_pulls upD upD_good upD_len upD_unit)

theorem D_off {w : ℂ} (h : w ∈ IGBlueprint.D) : w ∉ boundaryCircle := fun k => absurd (mem_D.1 h) (not_lt.2 (le_of_eq (show ‖w‖ = 1 from k).symm))

/-- The open side of a chart does not meet the curve of its rim. -/
theorem side_off {q : QuantumChart} {D : Window} (h : Fits q D) : Disjoint (q.embed '' IGBlueprint.D) (q.embed '' boundaryCircle) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact D_off hx (h.2 (circle_cB hy) (D_cB hx) e ▸ hy)

/-- Near a point y of the rim the side is contained in a connected part of it in O. -/
theorem half_disk {q : QuantumChart} {D : Window} (h : Fits q D) {y : Sph} (hy : y ∈ q.embed '' boundaryCircle) {O : Set Sph} (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ H G : Set Sph, IsPreconnected H ∧ H ⊆ q.embed '' IGBlueprint.D ∩ O ∧ IsOpen G ∧ y ∈ G ∧ q.embed '' IGBlueprint.D ∩ G ⊆ H := by
  obtain ⟨c, hc, rfl⟩ := hy
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hO.preimage q.continuous_embed) c hyO
  have hK : IsCompact (cB \ Metric.ball c r) := by rw [cB_eq]; exact (isCompact_closedBall _ _).diff Metric.isOpen_ball
  refine ⟨q.embed '' (IGBlueprint.D ∩ Metric.ball c r), (q.embed '' (cB \ Metric.ball c r))ᶜ, ?_, ?_, (hK.image q.continuous_embed).isClosed.isOpen_compl, ?_, ?_⟩
  · exact (((convex_ball (0 : ℂ) 1).inter (convex_ball c r)).isPreconnected).image _ q.continuous_embed.continuousOn
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨mem_image_of_mem _ hx.1, hb hx.2⟩
  · rintro ⟨x, hx, e⟩
    exact hx.2 (h.2 hx.1 (circle_cB hc) e ▸ Metric.mem_ball_self hr)
  · rintro _ ⟨⟨x, hx, rfl⟩, hG⟩
    refine mem_image_of_mem _ ⟨hx, ?_⟩
    by_contra k; exact hG (mem_image_of_mem _ ⟨D_cB hx, k⟩)

theorem curve_eq {g : PlaneField} {q : Bool → QuantumChart} (h : TwoSided g q) (s : Bool) : (q s).embed '' boundaryCircle = (q false).embed '' boundaryCircle := by
  cases s
  · rfl
  · exact h.curve

theorem side_open {q : QuantumChart} {D : Window} (h : Fits q D) : IsOpen (q.embed '' IGBlueprint.D) := by
  obtain ⟨⟨R, -, h2⟩, -⟩ := h
  rw [embed_image h2]; exact h2.2.1.1

/-- The two sides of the first curve. -/
theorem two_cover {g : PlaneField} {q : Bool → QuantumChart} (h : TwoSided g q) {x : Sph} (hx : x ∉ (q false).embed '' boundaryCircle) : ∃ s, x ∈ (q s).embed '' IGBlueprint.D := by
  rcases h.cover.ge (mem_univ x) with (k | k) | k
  exacts [⟨_, k⟩, ⟨_, k⟩, absurd k hx]

theorem two_apart {g : PlaneField} {q : Bool → QuantumChart} (h : TwoSided g q) {s r : Bool} {x : Sph} (h1 : x ∈ (q s).embed '' IGBlueprint.D) (h2 : x ∈ (q r).embed '' IGBlueprint.D) : s = r := by
  cases s <;> cases r
  · rfl
  · exact (disjoint_left.1 h.apart h1 h2).elim
  · exact (disjoint_left.1 h.apart h2 h1).elim
  · rfl

/-- **Near a point where the curves agree, a side of the second curve is a side of the first one.** -/
theorem side_match {g g' : PlaneField} {q q' : Bool → QuantumChart} (h : TwoSided g q) (h' : TwoSided g' q') {O : Set Sph} (hO : IsOpen O) {y : Sph} (hyO : y ∈ O)
    (hy : y ∈ (q false).embed '' boundaryCircle) (hC : (q false).embed '' boundaryCircle ∩ O = (q' false).embed '' boundaryCircle ∩ O) :
    ∃ (s : Bool) (G : Set Sph), IsOpen G ∧ y ∈ G ∧ G ⊆ O ∧ (q s).embed '' IGBlueprint.D ∩ G = (q' false).embed '' IGBlueprint.D ∩ G := by
  have hy' := (hC.subset ⟨hy, hyO⟩).1
  have key : ∀ r : Bool, ∃ (s : Bool) (G : Set Sph), IsOpen G ∧ y ∈ G ∧ (q' r).embed '' IGBlueprint.D ∩ G ⊆ (q s).embed '' IGBlueprint.D := by
    intro r
    obtain ⟨D', f'⟩ := h'.fits r
    obtain ⟨H, G, h1, h2, h3, h4, h5⟩ := half_disk f' (by rw [curve_eq h' r]; exact hy') hO hyO
    have off : ∀ x ∈ H, x ∉ (q false).embed '' boundaryCircle := fun x hx k =>
      disjoint_left.1 (side_off f') (h2 hx).1 (by rw [curve_eq h' r]; exact (hC.subset ⟨k, (h2 hx).2⟩).1)
    have op : ∀ s, IsOpen ((q s).embed '' IGBlueprint.D) := fun s => by obtain ⟨D, f⟩ := h.fits s; exact side_open f
    by_cases hn : (H ∩ (q false).embed '' IGBlueprint.D).Nonempty
    · refine ⟨false, G, h3, h4, h5.trans ?_⟩
      refine h1.subset_left_of_subset_union (op false) (op true) h.apart (fun x hx => ?_) hn
      obtain ⟨s, k⟩ := two_cover h (off x hx)
      cases s
      exacts [.inl k, .inr k]
    · refine ⟨true, G, h3, h4, h5.trans fun x hx => ?_⟩
      obtain ⟨s, k⟩ := two_cover h (off x hx)
      cases s
      exacts [(hn ⟨x, hx, k⟩).elim, k]
  obtain ⟨s, G, a1, a2, a3⟩ := key false
  obtain ⟨r, G', b1, b2, b3⟩ := key true
  let N := G ∩ G' ∩ O
  have hN : IsOpen N := (a1.inter b1).inter hO
  have hyN : y ∈ N := ⟨⟨a2, b2⟩, hyO⟩
  have split : ∀ x ∈ N, x ∉ (q false).embed '' boundaryCircle → x ∈ (q' false).embed '' IGBlueprint.D ∨ x ∈ (q' true).embed '' IGBlueprint.D := by
    intro x hx k
    obtain ⟨v, hv⟩ := two_cover h' fun k' => k (hC.superset ⟨k', hx.2⟩).1
    cases v
    exacts [.inl hv, .inr hv]
  have offq : ∀ {v x}, x ∈ (q v).embed '' IGBlueprint.D → x ∉ (q false).embed '' boundaryCircle := fun {v x} hx k => by
    obtain ⟨D, f⟩ := h.fits v
    exact disjoint_left.1 (side_off f) hx (by rw [curve_eq h v]; exact k)
  have hne : r ≠ s := by
    rintro rfl
    -- the other side of the first curve would be empty near y
    have hcl : y ∈ closure ((q (!r)).embed '' IGBlueprint.D) := by
      rw [closure_image]
      obtain ⟨c, hc, e⟩ := (curve_eq h (!r)).superset hy
      exact ⟨c, circle_cB hc, e⟩
    obtain ⟨x, hx, k⟩ := mem_closure_iff.1 hcl N hN hyN
    rcases split x hx (offq k) with j | j
    · have := two_apart h k (a3 ⟨j, hx.1.1⟩); cases r <;> cases this
    · have := two_apart h k (b3 ⟨j, hx.1.2⟩); cases r <;> cases this
  refine ⟨s, N, hN, hyN, fun x hx => hx.2, ?_⟩
  ext x
  constructor
  · rintro ⟨k, hx⟩
    refine ⟨(split x hx (offq k)).resolve_right fun j => hne ?_, hx⟩
    exact two_apart h (b3 ⟨j, hx.1.2⟩) k
  · rintro ⟨k, hx⟩; exact ⟨a3 ⟨k, hx.1.1⟩, hx⟩

theorem side_length {g : PlaneField} {q : Bool → QuantumChart} (h : TwoSided g q) (s : Bool) : lng (q s) = lng (q false) := by
  cases s
  exacts [rfl, h.length]

/-- **Near such a point the lengths agree.** -/
theorem near {g g' : PlaneField} {q q' : Bool → QuantumChart} (h : TwoSided g q) (h' : TwoSided g' q') {U : Window} (hL : restrictField U g' = restrictField U g)
    {O : Set Sph} (hO : IsOpen O) {y : Sph} (hyO : y ∈ O) (hyU : y ∈ onSphere U) (hy : y ∈ (q false).embed '' boundaryCircle)
    (hC : (q false).embed '' boundaryCircle ∩ O = (q' false).embed '' boundaryCircle ∩ O) :
    ∃ G : Set Sph, IsOpen G ∧ y ∈ G ∧ (lng (q false)).restrict G = (lng (q' false)).restrict G := by
  obtain ⟨s, G, a1, a2, a3, a4⟩ := side_match h h' hO hyO hy hC
  obtain ⟨D, f⟩ := h.fits s
  obtain ⟨D', f'⟩ := h'.fits false
  let W : Window := ⟨pt ⁻¹' G ∩ points U, (a1.preimage OnePoint.continuous_coe).inter U.isOpen⟩
  have hWU : W ≤ U := fun x hx => hx.2
  have hW : points D ∩ points W = points D' ∩ points W := by
    ext x
    refine and_congr_left fun hx => ?_
    have hG : pt x ∈ G := hx.1
    rw [← f.mem_iff, ← f'.mem_iff]
    have := Set.ext_iff.1 a4 (pt x)
    simpa only [mem_inter_iff, hG, and_true] using this
  have hr : restrictField W g = restrictField W g' := by
    rw [← P202.restrict_restrict le_top hWU g, ← P202.restrict_restrict le_top hWU g', hL]
  refine ⟨onSphere W, open_on W, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hyU; exact ⟨x, ⟨a2, hx⟩, rfl⟩
  · rw [← side_length h s]
    exact length_local f f' hW (h.pulls s) (h'.pulls false) hr (h.good s) (h'.good false)

/-- **One arc of two curves has one length.** -/
theorem arcs_eq {g g' : PlaneField} {q q' : Bool → QuantumChart} (h : TwoSided g q) (h' : TwoSided g' q') {U : Window} (hL : restrictField U g' = restrictField U g)
    {J : Set Sph} {t t' : ℝ} (A : Arc (lng (q false)) ((q false).embed '' boundaryCircle) J t) (A' : Arc (lng (q' false)) ((q' false).embed '' boundaryCircle) J t')
    (hJ : J ⊆ onSphere U) : t = t' := by
  obtain ⟨E, e1, e2⟩ := A.ends
  obtain ⟨E', e1', e2'⟩ := A'.ends
  obtain ⟨D, f⟩ := h.fits false
  obtain ⟨D', f'⟩ := h'.fits false
  have hN : (E ∪ E').Finite := e1.union e1'
  have loc : ∀ y : (J \ (E ∪ E') : Set Sph), ∃ G : Set Sph, IsOpen G ∧ y.1 ∈ G ∧ (lng (q false)).restrict G = (lng (q' false)).restrict G := by
    rintro ⟨y, hy, hn⟩
    obtain ⟨G, g1, g2, g3⟩ := e2 y ⟨hy, fun k => hn (.inl k)⟩
    obtain ⟨G', g1', g2', g3'⟩ := e2' y ⟨hy, fun k => hn (.inr k)⟩
    refine near h h' hL (g1.inter g1') ⟨g2, g2'⟩ (hJ hy) (A.sub hy) ?_
    ext x
    exact ⟨fun k => ⟨A'.sub (g3 ⟨k.1, k.2.1⟩), k.2⟩, fun k => ⟨A.sub (g3' ⟨k.1, k.2.2⟩), k.2⟩⟩
  choose G g1 g2 g3 using loc
  obtain ⟨T, hT, eT⟩ := TopologicalSpace.isOpen_iUnion_countable G g1
  have : Countable T := hT.to_subtype
  have hr : (lng (q false)).restrict (⋃ y : T, G y) = (lng (q' false)).restrict (⋃ y : T, G y) := Measure.restrict_iUnion_congr.2 fun y => g3 y
  have hs : J \ (E ∪ E') ⊆ ⋃ y : T, G y := by
    rw [iUnion_subtype, eT]; exact fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, g2 ⟨y, hy⟩⟩
  have mJ : MeasurableSet (J \ (E ∪ E')) := A.closed.measurableSet.diff hN.measurableSet
  have null : ∀ {q : QuantumChart} {D : Window}, Fits q D → GoodDisk q.disk → lng q (J \ (E ∪ E')) = lng q J := fun {q D} f g => by
    have : NullSingletonClass (lng q) := ⟨lng_atom f g⟩
    exact measure_sdiff_null (hN.measure_zero _)
  have e := congrArg (fun m : Measure Sph => m (J \ (E ∪ E'))) hr
  simp only [Measure.restrict_apply mJ, inter_eq_left.2 hs] at e
  rw [null f (h.good false), null f' (h'.good false)] at e
  rw [← A.length, ← A'.length, e]

/-! ### The similarity -/

section Move
variable {z a : ℂ}

/-- The charts of the moved and raised field. -/
def mv (z : ℂ) (ha : a ≠ 0) (τ : ℝ) (q : QuantumChart) : QuantumChart := mvC z ha (upD τ q.disk) q

theorem mv_image (ha : a ≠ 0) (τ : ℝ) (q : QuantumChart) (A : Set ℂ) : (mv z ha τ q).embed '' A = (P1917.aff z a ha).symm '' (q.embed '' A) := by
  rw [image_image]; rfl

theorem mv_lng (ha : a ≠ 0) (τ : ℝ) (q : QuantumChart) : lng (mv z ha τ q) = ENNReal.ofReal (Real.exp τ) • (lng q).map (P1917.aff z a ha).symm := by
  have mq := q.continuous_embed.measurable
  have mf := (P1917.aff z a ha).symm.continuous.measurable
  unfold lng
  rw [show ((mv z ha τ q).disk.2.2 : Measure ℂ) = _ from upD_len τ q.disk, show (mv z ha τ q).embed = (P1917.aff z a ha).symm ∘ q.embed from rfl,
    Measure.map_smul _ (mf.comp mq).aemeasurable, Measure.map_map mf mq]

theorem moved (ha : a ≠ 0) (τ : ℝ) {g : PlaneField} {q : Bool → QuantumChart} (h : TwoSided g q) :
    TwoSided (shift (MoT.S03F1.comp ⊤ (fun w => z + a * w) g) (2 * Real.log ‖a‖ + τ)) fun s => mv z ha τ (q s) where
  fits s := by obtain ⟨D, f⟩ := h.fits s; exact ⟨_, mvC_fits z ha _ f⟩
  pulls s := by
    obtain ⟨D, f⟩ := h.fits s
    have hQ : MoT.Q 2 = 2 := by unfold MoT.Q QuantumZipper.Qc; norm_num
    have k := mvC_pulls z ha (upD τ (q s).disk) f 2 τ (by rw [hQ]; exact h.pulls s)
    rw [hQ, ← upD_unit] at k
    exact k
  good s := upD_good τ (h.good s)
  curve := by rw [mv_image, mv_image, h.curve]
  cover := by rw [mv_image, mv_image, mv_image, ← image_union, ← image_union, h.cover, image_univ, (P1917.aff z a ha).symm.surjective.range_eq]
  apart := by rw [mv_image, mv_image]; exact (disjoint_image_iff (P1917.aff z a ha).symm.injective).2 h.apart
  length := by
    have e : lng (q true) = lng (q false) := h.length
    show lng (mv z ha τ (q true)) = lng (mv z ha τ (q false))
    rw [mv_lng, mv_lng, e]

theorem arc_moved (ha : a ≠ 0) (τ : ℝ) {q : QuantumChart} {J : Set Sph} {t : ℝ} (A : Arc (lng q) (q.embed '' boundaryCircle) J t) :
    Arc (lng (mv z ha τ q)) ((mv z ha τ q).embed '' boundaryCircle) (affineSphere z a ⁻¹' J) (Real.exp τ * t) := by
  have eF : (P1917.aff z a ha : Sph → Sph) = affineSphere z a := P1991.move_coe ha
  rw [mv_image, ← eF, ← Homeomorph.image_symm]
  set F := P1917.aff z a ha
  refine ⟨F.symm.isClosedMap _ A.closed, image_mono A.sub, ?_, ?_⟩
  · rw [mv_lng, Measure.smul_apply, Measure.map_apply F.symm.continuous.measurable (F.symm.isClosedMap _ A.closed).measurableSet, preimage_image_eq _ F.symm.injective,
      smul_eq_mul, ENNReal.toReal_mul, A.length, ENNReal.toReal_ofReal (Real.exp_pos τ).le]
  · obtain ⟨E, e1, e2⟩ := A.ends
    refine ⟨F.symm '' E, e1.image _, ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, hn⟩
    obtain ⟨G, g1, g2, g3⟩ := e2 y ⟨hy, fun k => hn (mem_image_of_mem _ k)⟩
    exact ⟨F.symm '' G, F.symm.isOpenMap _ g1, mem_image_of_mem _ g2, by rw [← image_inter F.symm.injective]; exact image_mono g3⟩

end Move

/-- **`P2023.Gap3`.** -/
theorem Gap3_of : CriticalFK.P2023.Gap3 := by
  intro g g' q q' h h' z a t U ha ht hL p hp p' hp' l l' u w u' w' h0 h1 h2 h0' h1' h2' hJ hU
  obtain ⟨D, f⟩ := h.fits false
  obtain ⟨D', f'⟩ := h'.fits false
  have A := arc_moved (z := z) ha (-Real.log t) (arc_form f (h.good false) hp l h0 h1 h2)
  have A' := arc_form f' (h'.good false) hp' l' h0' h1' h2'
  have e := arcs_eq (moved ha (-Real.log t) h) h' hL A (by unfold arcOf at hJ; rw [← hJ]; exact A') (by unfold arcOf at hJ hU; rw [← hJ]; exact hU)
  rw [← e, Real.exp_neg, Real.exp_log ht, inv_mul_eq_div]

end CriticalFK.P2216
#print axioms CriticalFK.P2216.Gap3_of
