import CriticalFK.P225LoewnerGrowth
import IGBlueprint.Lib.N49_2FinTgrPhy
import CriticalFK.P225Go4

/-!
# P225: the coordinate change between two charts up to the line

`Chg φ ψ D R W J`: on the open set `W` of the half-plane the chart `φ` runs in the region `R` of the chart `ψ`, and the real points `J` are
inner points of the line for `W`. `Chg.mv` is `ψ⁻¹ ∘ φ` with its limits at `J` (`mv_real`). It is continuous and injective, and
increasing near each point of `J` which does not go to infinity (`near`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib

theorem half_ball_pre (x : ℂ) (r : ℝ) : IsPreconnected (H ∩ ball x r) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

theorem real_closure_H (t : ℝ) : (t : ℂ) ∈ closure H := by
  have : (t : ℂ) ∈ {w : ℂ | 0 ≤ w.im} := by simp
  rwa [← Complex.closure_setOfPred_lt_im] at this

instance neBot_real (t : ℝ) : NeBot (𝓝[H] (t : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (real_closure_H t)

/-- A map into the half-plane has a limit at a real point if its image under the chart has one. -/
theorem lift_limit {f : SphereMap} {Ω : Region} (hf : Extended f half Ω) {G : ℂ → Sph} {t r : ℝ} (hr : 0 < r)
    (hG : ContinuousOn G (H ∩ ball (t : ℂ) r)) (hGh : MapsTo G (H ∩ ball (t : ℂ) r) half) {q : Sph}
    (hq : Tendsto (fun z => f (G z)) (𝓝[H] (t : ℂ)) (𝓝 q)) :
    ∃ y ∈ closure half, f y = q ∧ Tendsto G (𝓝[H] (t : ℂ)) (𝓝 y) := by
  let ι := {ρ : ℝ // 0 < ρ ∧ ρ ≤ r}
  let B : ι → Set ℂ := fun ρ => H ∩ ball (t : ℂ) ρ.1
  have hBn : ∀ i, B i ∈ 𝓝[H] (t : ℂ) := fun i => inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ i.2.1))
  have hBr : ∀ i, B i ⊆ H ∩ ball (t : ℂ) r := fun i => inter_subset_inter_right _ (ball_subset_ball i.2.2)
  have : Nonempty ι := ⟨⟨r, hr, le_rfl⟩⟩
  let K : ι → Set Sph := fun i => closure (G '' B i)
  have hpre : IsPreconnected (⋂ i, K i) := by
    refine Lib.N11_4.isPreconnected_iInter_directed K ?_ (fun _ => isClosed_closure) fun i =>
      ((half_ball_pre _ _).image _ (hG.mono (hBr i))).closure
    intro i j
    refine ⟨⟨min i.1 j.1, lt_min i.2.1 j.2.1, (min_le_left _ _).trans i.2.2⟩, closure_mono (image_mono ?_), closure_mono (image_mono ?_)⟩
    · exact inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
    · exact inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
  have hhalf : (⋂ i, K i) ⊆ closure half := fun y hy => by
    let i : ι := Classical.arbitrary ι
    refine closure_mono ?_ (mem_iInter.1 hy i)
    rintro _ ⟨x, hx, rfl⟩
    exact hGh (hBr i hx)
  have hval : ∀ y ∈ ⋂ i, K i, f y = q := by
    intro y hy
    by_contra hne
    obtain ⟨A, B', hA, hB', hyA, hqB, hd⟩ := t2_separation hne
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hq (hB'.mem_nhds hqB))
    let i : ι := ⟨min ε r, lt_min hε hr, min_le_right _ _⟩
    have hyC := mem_iInter.1 hy i
    have hyc : ContinuousWithinAt f (G '' B i) y := (hf.2 y (hhalf hy)).mono (by
      rintro _ ⟨x, hx, rfl⟩; exact subset_closure (hGh (hBr i hx)))
    obtain ⟨_, ⟨x, hx, rfl⟩, h2⟩ : ∃ z ∈ G '' B i, f z ∈ A := by
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 (hyc.mem_closure_image hyC) A hA hyA
      obtain ⟨z', h3, rfl⟩ := hz'
      exact ⟨z', h3, hz⟩
    exact disjoint_left.1 hd h2 (h1 ⟨ball_subset_ball (min_le_left _ _) hx.2, hx.1⟩)
  have hclus : ∀ y, ClusterPt y (map G (𝓝[H] (t : ℂ))) → y ∈ ⋂ i, K i := fun y hy => mem_iInter.2 fun i =>
    mem_closure_iff_clusterPt.2 (hy.mono (le_principal_iff.2 (image_mem_map (hBn i))))
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map G (𝓝[H] (t : ℂ)))
  have hyK := hclus y hy
  refine ⟨y, hhalf hyK, hval y hyK, le_nhds_of_unique_clusterPt fun z hz => ?_⟩
  by_contra hne
  exact MoT.Sec23.not_const_on_connected hf hpre hhalf (hclus z hz) hyK hne q hval

theorem exists_window {f : SphereMap} {R : Region} (hf : Extended f half R) (hp : pole ∉ R) : ∃ U : Window, R = onSphere U := by
  refine ⟨⟨{z : ℂ | pt z ∈ R}, hf.1.2.1.1.preimage OnePoint.continuous_coe⟩, ?_⟩
  ext q
  constructor
  · intro hq
    rcases q with _ | z
    · exact absurd hq hp
    · exact ⟨z, hq, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact hz

/-- The setting of a coordinate change. -/
structure Chg (φ ψ : SphereMap) (D R : Region) (W : Set ℂ) (J : Set ℝ) : Prop where
  A : Extended φ half D
  B : Extended ψ half R
  poleA : pole ∉ D
  poleB : pole ∉ R
  opn : IsOpen W
  up : W ⊆ H
  maps : ∀ z ∈ W, φ (pt z) ∈ R
  nhd : ∀ x ∈ J, ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ W ∧ Ioo (x - r) (x + r) ⊆ J
  off : ∀ x ∈ J, φ (realPt x) ∉ R

/-- The coordinate change on the open set. -/
def pre (φ ψ : SphereMap) (z : ℂ) : Sph := InverseOn ψ half (φ (pt z))

/-- The coordinate change with its limits at the line, as a point of the sphere and as a number. -/
def mvS (φ ψ : SphereMap) (W : Set ℂ) : ℂ → Sph := extendFrom W (pre φ ψ)
def mv (φ ψ : SphereMap) (W : Set ℂ) (z : ℂ) : ℂ := value (mvS φ ψ W z)

namespace Chg

variable {φ ψ : SphereMap} {D R : Region} {W : Set ℂ} {J : Set ℝ} (C : Chg φ ψ D R W J)
include C

theorem pre_mem {z : ℂ} (hz : z ∈ W) : pre φ ψ z ∈ half ∧ ψ (pre φ ψ z) = φ (pt z) := MoT.Items.Sup.inv_mem C.B (C.maps z hz)

theorem pre_cont : ContinuousOn (pre φ ψ) W := by
  refine (MoT.Items.Sup.inv_cont C.B).comp ?_ fun z hz => C.maps z hz
  exact C.A.2.comp OnePoint.continuous_coe.continuousOn fun z hz => subset_closure ⟨z, C.up hz, rfl⟩

theorem mvS_eq {z : ℂ} (hz : z ∈ W) : mvS φ ψ W z = pre φ ψ z :=
  extendFrom_eq (subset_closure hz) (C.pre_cont z hz)

theorem nhds_eq {x : ℝ} (hx : x ∈ J) : 𝓝[W] (x : ℂ) = 𝓝[H] (x : ℂ) := by
  obtain ⟨r, hr, h1, -⟩ := C.nhd x hx
  refine le_antisymm (nhdsWithin_mono _ C.up) (nhdsWithin_le_iff.2 ?_)
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))) h1

theorem phi_lim (x : ℝ) : Tendsto (fun z => φ (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (φ (realPt x))) := by
  refine ((C.A.2 (realPt x) (N9_8.realPt_mem_closure_half x)).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
  · exact eventually_mem_nhdsWithin.mono fun z hz => subset_closure ⟨z, hz, rfl⟩

/-- **The limit at a real point.** -/
theorem lim {x : ℝ} (hx : x ∈ J) : Tendsto (pre φ ψ) (𝓝[H] (x : ℂ)) (𝓝 (mvS φ ψ W x)) ∧ mvS φ ψ W x ∈ closure half ∧
    ψ (mvS φ ψ W x) = φ (realPt x) := by
  obtain ⟨r, hr, h1, -⟩ := C.nhd x hx
  obtain ⟨y, hy, h2, h3⟩ := lift_limit C.B hr (C.pre_cont.mono h1) (fun z hz => (C.pre_mem (h1 hz)).1)
    ((C.phi_lim x).congr' (by
      filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))] with z hz
      exact (C.pre_mem (h1 hz)).2.symm))
  have e : mvS φ ψ W x = y := by
    have hcl : (x : ℂ) ∈ closure W := by
      rw [mem_closure_iff_nhdsWithin_neBot, C.nhds_eq hx]; infer_instance
    exact extendFrom_eq hcl (by rw [C.nhds_eq hx]; exact h3)
  rw [e]; exact ⟨h3, hy, h2⟩

theorem not_half {x : ℝ} (hx : x ∈ J) : mvS φ ψ W x ∉ half := fun h => C.off x hx ((C.lim hx).2.2 ▸ C.B.1.2.2.1.mapsTo h)

theorem mvS_cont : ContinuousOn (mvS φ ψ W) (W ∪ Complex.ofReal '' J) := by
  refine continuousOn_extendFrom ?_ ?_
  · rintro _ (h | ⟨x, hx, rfl⟩)
    · exact subset_closure h
    · rw [mem_closure_iff_nhdsWithin_neBot, C.nhds_eq hx]; infer_instance
  · rintro _ (h | ⟨x, hx, rfl⟩)
    · exact ⟨_, C.pre_cont _ h⟩
    · exact ⟨_, by rw [C.nhds_eq hx]; exact (C.lim hx).1⟩

theorem pt_mv {z : ℂ} (hz : z ∈ W) : pt (mv φ ψ W z) = pre φ ψ z ∧ mv φ ψ W z ∈ H := by
  have h := (C.pre_mem hz).1
  obtain ⟨y, hy, e⟩ := id h
  unfold mv
  rw [C.mvS_eq hz, ← e]
  exact ⟨rfl, hy⟩

/-- A real point which does not go to infinity goes to a real point. -/
theorem mv_real {x : ℝ} (hx : x ∈ J) (hp : mvS φ ψ W x ≠ pole) : realPt (mv φ ψ W x).re = mvS φ ψ W x ∧ (mv φ ψ W x).im = 0 := by
  obtain ⟨-, h1, -⟩ := C.lim hx
  have h2 := C.not_half hx
  unfold mv
  revert h1 h2 hp
  generalize mvS φ ψ W x = q
  intro hp h1 h2
  rcases q with _ | y
  · exact absurd rfl hp
  · have h3 : 0 ≤ y.im := closure_half_im h1
    have h4 : y.im = 0 := le_antisymm (not_lt.1 fun h => h2 ⟨y, h, rfl⟩) h3
    exact ⟨congrArg pt (Complex.ext rfl h4.symm), h4⟩

theorem mv_inj : InjOn (mv φ ψ W) W := fun a ha b hb h => by
  have h1 : pre φ ψ a = pre φ ψ b := by rw [← (C.pt_mv ha).1, ← (C.pt_mv hb).1, h]
  have h2 : φ (pt a) = φ (pt b) := by rw [← (C.pre_mem ha).2, ← (C.pre_mem hb).2, h1]
  exact OnePoint.coe_injective (C.A.1.2.2.1.injOn ⟨a, C.up ha, rfl⟩ ⟨b, C.up hb, rfl⟩ h2)

theorem mv_cont : ContinuousOn (mv φ ψ W) {z | z ∈ W ∪ Complex.ofReal '' J ∧ mvS φ ψ W z ≠ pole} := by
  intro z hz
  have h1 : ContinuousAt value (mvS φ ψ W z) := by
    have h2 := hz.2
    revert h2
    generalize mvS φ ψ W z = q
    intro h2
    rcases q with _ | y
    · exact absurd rfl h2
    · exact N59_2Fin.continuousAt_value
  exact ContinuousAt.comp_continuousWithinAt (f := mvS φ ψ W) h1 ((C.mvS_cont z hz.1).mono fun _ h => h.1)

theorem mv_diff : DifferentiableOn ℂ (mv φ ψ W) W := by
  obtain ⟨U, rfl⟩ := exists_window C.B C.poleB
  obtain ⟨U', rfl⟩ := exists_window C.A C.poleA
  obtain ⟨-, -, h1, -, -, -⟩ := N49_2Fin.chart_ext C.B
  obtain ⟨h2, -, -, -, -, h3⟩ := N49_2Fin.chart_ext C.A
  have h4 : MapsTo (localCoord φ) W (points U) := fun z hz => by
    have := C.maps z hz
    rw [h3 z (C.up hz)] at this
    obtain ⟨y, hy, e⟩ := this
    exact OnePoint.coe_injective e ▸ hy
  refine (h1.comp (h2.mono C.up) h4).congr fun z hz => ?_
  show value (mvS φ ψ W z) = value (InverseOn ψ half (pt (localCoord φ z)))
  rw [C.mvS_eq hz, ← h3 z (C.up hz)]; rfl

/-- **Near a real point of finite value the change is increasing on the line, and covers a half ball.** -/
theorem near {x : ℝ} (hx : x ∈ J) (hp : mvS φ ψ W x ≠ pole) : ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ W ∧ Ioo (x - r) (x + r) ⊆ J ∧
    (∀ y ∈ Ioo (x - r) (x + r), mvS φ ψ W y ≠ pole) ∧ StrictMonoOn (fun y : ℝ => (mv φ ψ W y).re) (Ioo (x - r) (x + r)) ∧
    ∀ s ∈ Ioc 0 r, ∃ δ > 0, H ∩ ball (mv φ ψ W x) δ ⊆ mv φ ψ W '' (H ∩ ball (x : ℂ) s) := by
  have hball : ∀ {y s : ℝ}, (y : ℂ) ∈ ball (x : ℂ) s ↔ y ∈ Ioo (x - s) (x + s) := fun {y s} => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  obtain ⟨r₁, hr₁, h1, h2⟩ := C.nhd x hx
  obtain ⟨r₂, hr₂, h3⟩ : ∃ r₂ > 0, ∀ z ∈ ball (x : ℂ) r₂, z ∈ W ∪ Complex.ofReal '' J → mvS φ ψ W z ≠ pole := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 ((C.mvS_cont _ (Or.inr ⟨x, hx, rfl⟩)).preimage_mem_nhdsWithin
      (isOpen_compl_singleton.mem_nhds hp))
    exact ⟨ε, hε, fun z hz hz' => h ⟨hz, hz'⟩⟩
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hW : H ∩ ball (x : ℂ) r ⊆ W := (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))).trans h1
  have hJ : Ioo (x - r) (x + r) ⊆ J := (Ioo_subset_Ioo (by linarith [min_le_left r₁ r₂]) (by linarith [min_le_left r₁ r₂])).trans h2
  have hnp : ∀ y ∈ Ioo (x - r) (x + r), mvS φ ψ W y ≠ pole := fun y hy =>
    h3 _ (ball_subset_ball (min_le_right _ _) (hball.2 hy)) (Or.inr ⟨y, hJ hy, rfl⟩)
  have hWr : ball (x : ℂ) r ∩ QuantumZipper.H ⊆ W := fun z hz => hW ⟨hz.2, hz.1⟩
  have hlim : ∀ t ∈ Ioo (x - r) (x + r), Tendsto (mv φ ψ W) (𝓝[H] (t : ℂ)) (𝓝 (mv φ ψ W t)) := fun t ht => by
    refine ((C.mv_cont _ ⟨Or.inr ⟨t, hJ ht, rfl⟩, hnp t ht⟩).tendsto).mono_left (nhdsWithin_le_iff.2 ?_)
    refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hball.2 ht)))) fun z hz => ?_
    exact ⟨Or.inl (hW hz), by rw [C.mvS_eq (hW hz)]; exact N7_4.ZipConj.pt_ne_pole _ |> fun h => by rw [← (C.pt_mv (hW hz)).1]; exact h⟩
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := N27_4.exists_schwarz_inj_extension_of_im_zero hr0 (C.mv_diff.mono hWr) (fun z hz => (C.pt_mv (hWr hz)).2)
    (C.mv_inj.mono hWr) fun t ht => by
      have h4 := (Complex.continuous_im.tendsto _).comp (hlim t ht)
      rwa [(C.mv_real (hJ ht) (hnp t ht)).2] at h4
  have g6 : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (G z).im := fun z hz hz' => by
    rw [g2 ⟨hz, hz'⟩]; exact (C.pt_mv (hWr ⟨hz, hz'⟩)).2
  have g7 : ∀ t ∈ Ioo (x - r) (x + r), G t = mv φ ψ W t := fun t ht => by
    refine tendsto_nhds_unique (((g1.continuousOn.continuousAt (isOpen_ball.mem_nhds (hball.2 ht))).tendsto).mono_left nhdsWithin_le_nhds) ((hlim t ht).congr' ?_)
    filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hball.2 ht)))] with z hz
    exact (g2 ⟨hz.2, hz.1⟩).symm
  refine ⟨r, hr0, hW, hJ, hnp, ?_, fun s hs => ?_⟩
  · have hpos : ∀ y ∈ Ioo (x - r) (x + r), 0 < (deriv G y).re := fun y hy => by
      obtain ⟨ρ, hρ, hs⟩ := Metric.isOpen_iff.1 isOpen_ball _ (hball.2 hy)
      exact (deriv_real_pos hρ (g1.mono hs) (g5.mono hs) (fun z hz => g3 z (hs hz)) fun z hz => g6 z (hs hz)).2
    have hdr : ∀ t ∈ Ioo (x - r) (x + r), HasDerivAt (fun t : ℝ => (G t).re) (deriv G t).re t := fun t ht =>
      ((g1.differentiableAt (isOpen_ball.mem_nhds (hball.2 ht))).hasDerivAt).real_of_complex
    have hm : StrictMonoOn (fun t : ℝ => (G t).re) (Ioo (x - r) (x + r)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (hdr t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Ioo] at ht
      rw [(hdr t ht).deriv]; exact hpos t ht
    exact hm.congr fun t ht => by simp only [g7 t ht]
  · have hs' : ball (x : ℂ) s ⊆ ball (x : ℂ) r := ball_subset_ball hs.2
    have ho : IsOpen (G '' ball (x : ℂ) s) := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (g1.mono hs') (g5.mono hs')
    have hxr : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    obtain ⟨δ, hδ, h4⟩ := Metric.isOpen_iff.1 ho (mv φ ψ W x) ⟨x, mem_ball_self hs.1, g7 x hxr⟩
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := h4 hy.2
    have hzH : z ∈ H := by
      by_contra hn
      have h5 : 0 < (G z).im := hy.1
      rcases (not_lt.1 (show ¬ (0 : ℝ) < z.im from hn)).lt_or_eq with h | h
      · exact absurd (g4 z (hs' hz) h) (not_lt.2 h5.le)
      · exact h5.ne' (g3 z (hs' hz) h)
    exact ⟨z, ⟨hzH, hz⟩, (g2 ⟨hs' hz, hzH⟩).symm⟩

/-- The real points whose image is finite. -/
theorem mv_inj_real : InjOn (mv φ ψ W) (W ∪ Complex.ofReal '' {x ∈ J | mvS φ ψ W x ≠ pole}) := by
  have hWr : ∀ z ∈ W, ∀ x ∈ J, mvS φ ψ W x ≠ pole → mv φ ψ W z ≠ mv φ ψ W x := fun z hz x hx hp h => by
    have h1 : 0 < (mv φ ψ W z).im := (C.pt_mv hz).2
    rw [h, (C.mv_real hx hp).2] at h1
    exact lt_irrefl _ h1
  rintro a (ha | ⟨x, ⟨hx, hxp⟩, rfl⟩) b (hb | ⟨y, ⟨hy, hyp⟩, rfl⟩) h
  · exact C.mv_inj ha hb h
  · exact absurd h (hWr a ha y hy hyp)
  · exact absurd h.symm (hWr b hb x hx hxp)
  · by_contra hne
    have hxy : 0 < dist (x : ℂ) y := dist_pos.2 hne
    obtain ⟨r, hr, h1, -, -, -, h2⟩ := C.near hx hxp
    obtain ⟨r', hr', h1', -, -, -, h2'⟩ := C.near hy hyp
    obtain ⟨δ, hδ, h3⟩ := h2 (min r (dist (x : ℂ) y / 2)) ⟨lt_min hr (by linarith), min_le_left _ _⟩
    obtain ⟨δ', hδ', h3'⟩ := h2' (min r' (dist (x : ℂ) y / 2)) ⟨lt_min hr' (by linarith), min_le_left _ _⟩
    have h0 := (C.mv_real hx hxp).2
    set q := mv φ ψ W x with hq
    have hm : 0 < min δ δ' / 2 := by have := lt_min hδ hδ'; linarith
    have h4 : ∀ e, min δ δ' ≤ e → q + (min δ δ' / 2 : ℝ) * Complex.I ∈ H ∩ ball q e := fun e he => by
      refine ⟨?_, ?_⟩
      · show 0 < (q + (min δ δ' / 2 : ℝ) * Complex.I).im
        rw [Complex.add_im, h0, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]; exact hm
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
        linarith
    obtain ⟨z, hz, e1⟩ := h3 (h4 δ (min_le_left _ _))
    obtain ⟨z', hz', e2⟩ := h3' (h ▸ h4 δ' (min_le_right _ _))
    have e3 : z = z' := C.mv_inj (h1 ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩) (h1' ⟨hz'.1, ball_subset_ball (min_le_left _ _) hz'.2⟩) (by rw [e1, e2, h])
    have d1 : dist z x < dist (x : ℂ) y / 2 := (mem_ball.1 hz.2).trans_le (min_le_right _ _)
    have d2 : dist z y < dist (x : ℂ) y / 2 := e3 ▸ (mem_ball.1 hz'.2).trans_le (min_le_right _ _)
    have := dist_triangle_left (x : ℂ) y z
    linarith

/-- **The root goes to the root.** -/
theorem mv_zero (h0 : (0 : ℝ) ∈ J) (hl : LocConn R (ψ (pt 0))) (he : ψ (pt 0) = φ (pt 0)) : mvS φ ψ W (0 : ℝ) = pt 0 := by
  obtain ⟨h1, -, -⟩ := C.lim h0
  have hz0 : pt 0 ∈ closure half := N9_8.realPt_mem_closure_half 0
  have h2 : ψ (pt 0) ∈ closure R := by
    have := (C.B.2 _ hz0).mono subset_closure
    have h3 := this.mem_closure_image hz0
    rwa [C.B.1.2.2.1.image_eq] at h3
  obtain ⟨y, -, -, h3⟩ := inverse_limit C.B h2 hl
  have h4 := inverse_limit_unique C.B hz0 rfl h3
  refine tendsto_nhds_unique h1 ?_
  rw [h4]
  refine h3.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · rw [he]; exact C.phi_lim 0
  · obtain ⟨r, hr, h5, -⟩ := C.nhd 0 h0
    filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))] with z hz
    exact C.maps z (h5 hz)

end Chg

end CriticalFK.P225
