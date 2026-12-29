import CriticalFK.P225Tail
import CriticalFK.P226Restart

/-!
# P225: the two paths are matched

`run_cut`: the stage time of a parameter of the path. `Tail.match4`: the field `h'` of the artificial half-plane and the field `g` after the
cut are matched on the smaller region, at the real points where the coordinate change is finite and keeps the side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N59_1Fin (Param)
open IGBlueprint.Lib.N72_8Fin.Tsn (StS)
open IGBlueprint.Lib.N62_4 (openingWord)
open QuantumZipper (Hbar)

theorem run_cut {w : Word} {X : Stage} (hX : Reg w X) (hw : w.ordered) (hl : X.life = ⊤) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ s, ∃ _ : CutAt w X s, X.path.run t = pt (X.η s) ∧ (X.segment s).trace = X.path.run '' Icc 0 t := by
  have hl0 : 0 < X.life := hl ▸ ENNReal.zero_lt_top
  obtain ⟨-, f2, f3, f4, -⟩ := hX.path_facts hl0 hl
  have hid : X.path = X.path.map id := by
    have h := N59_1Fin.part_of_map (G := id) f4 le_rfl one_pos le_rfl f4 f3 continuousOn_id (injOn_id _) rfl (image_id _)
    rw [N1_1.part_zero_one] at h
    exact h.symm
  obtain ⟨-, κ, k⟩ := P226.exists_ride hX hl continuousOn_id (injOn_id _) hid
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hpos : 0 < κ t := by have := k.mono 0 h0 t ht' ht.1 ht.2; rwa [k.zero] at this
  let C : CutAt w X (κ t) := ⟨hX, hw, hpos, hl ▸ ENNReal.coe_lt_top⟩
  refine ⟨κ t, C, k.run t ht' ht.2, ?_⟩
  ext q
  rw [C.mem_past]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨v, hv, rfl⟩ := k.surj s (hl ▸ ENNReal.coe_lt_top)
    refine ⟨v, ⟨hv.1, ?_⟩, k.run v ⟨hv.1, hv.2.le⟩ hv.2⟩
    by_contra h
    exact absurd hs (not_le.2 (k.mono t ht' v ⟨hv.1, hv.2.le⟩ (not_le.1 h) hv.2))
  · rintro ⟨v, hv, rfl⟩
    have hv1 : v < 1 := hv.2.trans_lt ht.2
    refine ⟨κ v, ?_, k.run v ⟨hv.1, hv1.le⟩ hv1⟩
    rcases hv.2.eq_or_lt with h | h
    · rw [h]
    · exact (k.mono v ⟨hv.1, hv1.le⟩ t ht' h ht.2).le

/-- The real points where the change of coordinate is used. -/
def Jg (φ ψ : SphereMap) (W' : Set ℂ) (J : Set ℝ) (v u : Word) : Set ℝ :=
  {x ∈ J | mvS φ ψ W' x ≠ pole ∧ (0 < x ↔ 0 < (mv φ ψ W' x).re) ∧ (x < 0 ↔ (mv φ ψ W' x).re < 0) ∧
    (x ≠ 0 → x ∉ v.marks ∧ (mv φ ψ W' x).re ∉ u.marks)}

theorem Chg.re_cont {φ ψ : SphereMap} {D R : Region} {W : Set ℂ} {J : Set ℝ} (C : Chg φ ψ D R W J) {x : ℝ} (hx : x ∈ J)
    (hp : mvS φ ψ W x ≠ pole) : ContinuousAt (fun t : ℝ => (mv φ ψ W t).re) x := by
  obtain ⟨r₀, hr₀, -, h2, h3, -, -⟩ := C.near hx hp
  have h6 := C.mv_cont _ ⟨Or.inr ⟨x, hx, rfl⟩, hp⟩
  have h7 : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝 x) (𝓝[{z | z ∈ W ∪ Complex.ofReal '' J ∧ mvS φ ψ W z ≠ pole}] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto x, ?_⟩
    filter_upwards [Ioo_mem_nhds (show x - r₀ < x by linarith) (show x < x + r₀ by linarith)] with t ht
    exact ⟨Or.inr ⟨t, h2 ht, rfl⟩, h3 t ht⟩
  exact (Complex.continuous_re.tendsto _).comp (h6.tendsto.comp h7)

theorem Jg_nhd {φ ψ : SphereMap} {D R : Region} {W : Set ℂ} {J : Set ℝ} (C : Chg φ ψ D R W J) {v u : Word} {J₀ : Set ℝ} (hJ : J₀ ⊆ J)
    (hz : mvS φ ψ W ((0 : ℝ) : ℂ) = pt 0) {x : ℝ} (hx : x ∈ Jg φ ψ W J₀ v u) {ρ : ℝ} (hρ : 0 < ρ) (hJρ : Ioo (x - ρ) (x + ρ) ⊆ J₀) :
    ∃ r > 0, r ≤ ρ ∧ Ioo (x - r) (x + r) ⊆ Jg φ ψ W J₀ v u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  obtain ⟨r₁, hr₁, -, -, a⟩ := C.isolated (N4_1.marks_finite u) (hJ h1)
  obtain ⟨r₂, hr₂, -, -, b, b', -⟩ := C.near (hJ h1) h2
  obtain ⟨r₃, hr₃, c⟩ : ∃ r₃ > 0, ∀ y ∈ Ioo (x - r₃) (x + r₃), y ≠ x → y ∉ v.marks := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (((N4_1.marks_finite v).subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds
      (show x ∈ (v.marks \ {x})ᶜ from fun h => h.2 rfl))
    refine ⟨ε, hε, fun y hy hyx hm => h (show y ∈ ball x ε from ?_) ⟨hm, hyx⟩⟩
    rwa [Real.ball_eq_Ioo]
  obtain ⟨r₄, hr₄, d⟩ : ∃ r₄ > 0, ∀ y ∈ Ioo (x - r₄) (x + r₄), (0 < y ↔ 0 < (mv φ ψ W y).re) ∧ (y < 0 ↔ (mv φ ψ W y).re < 0) := by
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : (mv φ ψ W ((0 : ℝ) : ℂ)).re = 0 := by
        unfold mv; rw [hz]; show (0 : ℂ).re = 0; simp
      have h00 : (0 : ℝ) ∈ Ioo (0 - r₂) (0 + r₂) := ⟨by linarith, by linarith⟩
      have h7 := fun y hy => b'.lt_iff_lt (a := 0) (b := y) h00 hy
      have h8 := fun y hy => b'.lt_iff_lt (a := y) (b := 0) hy h00
      refine ⟨r₂, hr₂, fun y hy => ⟨?_, ?_⟩⟩
      · have := h7 y hy; simp only [h0] at this; exact this.symm
      · have := h8 y hy; simp only [h0] at this; exact this.symm
    · have hc := C.re_cont (hJ h1) h2
      have hne : (mv φ ψ W x).re ≠ 0 := fun h => by
        rcases lt_or_gt_of_ne hx0 with h' | h'
        · exact absurd (h4.1 h') (by rw [h]; exact lt_irrefl _)
        · exact absurd (h3.1 h') (by rw [h]; exact lt_irrefl _)
      have hev : ∀ᶠ y : ℝ in 𝓝 x, (0 < y ↔ 0 < (mv φ ψ W y).re) ∧ (y < 0 ↔ (mv φ ψ W y).re < 0) := by
        rcases lt_or_gt_of_ne hx0 with h' | h'
        · filter_upwards [eventually_lt_nhds h', hc.eventually (gt_mem_nhds (h4.1 h'))] with y e1 e2
          exact ⟨iff_of_false (not_lt.2 e1.le) (not_lt.2 e2.le), iff_of_true e1 e2⟩
        · filter_upwards [eventually_gt_nhds h', hc.eventually (lt_mem_nhds (h3.1 h'))] with y e1 e2
          exact ⟨iff_of_true e1 e2, iff_of_false (not_lt.2 e1.le) (not_lt.2 e2.le)⟩
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨ε, hε, fun y hy => h ?_⟩
      rwa [← mem_ball, Real.ball_eq_Ioo]
  refine ⟨min ρ (min (min r₁ r₂) (min r₃ r₄)), by positivity, min_le_left _ _, fun y hy => ?_⟩
  have key : ∀ s, min ρ (min (min r₁ r₂) (min r₃ r₄)) ≤ s → y ∈ Ioo (x - s) (x + s) := fun s hs => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have k1 := key r₁ (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have k2 := key r₂ (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have k3 := key r₃ (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have k4 := key r₄ (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  refine ⟨hJρ (key ρ (min_le_left _ _)), b y k2, (d y k4).1, (d y k4).2, fun hy0 => ?_⟩
  by_cases hyx : y = x
  · subst hyx; exact h5 hy0
  · exact ⟨c y k3 hyx, (a y k1 hyx).2⟩

variable {E : Set StS} {V U : Window} {f : SphereMap} {T : ProtectionCode} {p : DirectedPortion} {σ : ℝ} {ψ : SphereMap} {R : Region}
  {Y : Stage} {u : Word} {g h' : HField} {Q : Set Sph} {O O' : Set ℂ}

theorem Tail.match4 (L : Tail E V U f T p σ ψ R Y u g) (hf : T.Fits V U f p σ) (H2 : Reg2 T.chart V Q O O')
    (hfld : restrictField (win (Wr O)) h' = pullAdd (win (Wr O)) (mv T.chart ψ (Wr O')) (fun _ => 0) g) :
    Match4 T.word u h' g (mv T.chart ψ (Wr O')) (Wr O) (Jg T.chart ψ (Wr O') (Jr O) T.word u) := by
  have C := L.chg hf H2
  obtain ⟨i1, i2, i3⟩ := inner H2.opn' H2.sub
  have hJ : Jr O ⊆ Jr O' := fun x ⟨h1, r, hr, h2⟩ => ⟨H2.sub (subset_closure h1), r, hr, h2.trans i1⟩
  have hs : Wr O ∪ Complex.ofReal '' (Jg T.chart ψ (Wr O') (Jr O) T.word u) ⊆
      Wr O' ∪ Complex.ofReal '' {x ∈ Jr O' | mvS T.chart ψ (Wr O') x ≠ pole} :=
    union_subset_union i1 (image_mono fun x hx => ⟨hJ hx.1, hx.2.1⟩)
  refine ⟨Wr_open H2.opn, Wr_sub.trans inter_subset_left, C.mv_diff.mono i1, C.mv_inj_real.mono hs, C.mv_maps.mono_left i1, hfld, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, h1, h2⟩ := Jr_nhd H2.opn x hx.1
    obtain ⟨r', hr', h3, h4⟩ := Jg_nhd C hJ (L.mvS_zero hf H2) hx hr h2
    exact ⟨r', hr', (inter_subset_inter_right _ (ball_subset_ball h3)).trans h1, h4⟩
  · refine C.mv_cont.mono fun z hz => ?_
    rcases hs hz with h | ⟨x, hx, rfl⟩
    · refine ⟨Or.inl h, ?_⟩
      rw [C.mvS_eq h]
      obtain ⟨w, -, e⟩ := (C.pre_mem h).1
      rw [← e]; exact OnePoint.coe_ne_infty _
    · exact ⟨Or.inr ⟨x, hx.1, rfl⟩, hx.2⟩
  · exact fun x hx => ⟨(C.mv_real (hJ hx.1) hx.2.1).2, hx.2.2.1, hx.2.2.2.1⟩
  · exact fun x hx => hx.2.2.2.2

theorem Tail.zero_mem (L : Tail E V U f T p σ ψ R Y u g) (hf : T.Fits V U f p σ) (H2 : Reg2 T.chart V Q O O') :
    (0 : ℝ) ∈ Jg T.chart ψ (Wr O') (Jr O) T.word u ∧ mv T.chart ψ (Wr O') 0 = 0 := by
  have hz := L.mvS_zero hf H2
  have h0 : mv T.chart ψ (Wr O') ((0 : ℝ) : ℂ) = 0 := by unfold mv; rw [hz]; rfl
  have h0' : mv T.chart ψ (Wr O') 0 = 0 := by simpa using h0
  refine ⟨⟨Jr_zero H2.opn H2.zero, by rw [hz]; exact OnePoint.coe_ne_infty _, ?_, ?_, fun h => absurd rfl h⟩, h0'⟩
  · rw [h0]; simp
  · rw [h0]; simp

end CriticalFK.P225
