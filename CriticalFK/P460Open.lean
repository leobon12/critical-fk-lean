import CriticalFK.P460Cells

/-! P460: an interval of the boundary which no final cell touches. Beside a line of the tree lies on one side a fresh copy of the
whole tree, on the other side final cells; two final cells have disjoint closures. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore shore_cases)
open MoT.S12G (shore_not_half)
open scoped ENNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201

/-- Two final cells have disjoint closures. -/
def DJ (ω : Om) : Prop := ∀ ν ν', Lf ω ν → Lf ω ν' → ν ≠ ν' → Disjoint (CC ν ω) (CC ν' ω)

theorem ae_dj (h : S43.U6_1a) : ∀ᵐ ω ∂TT.P, DJ ω := by
  refine to_tree ⟨h.1, h.2.1⟩ (ae_loops h) fun ω h hm hB ν ν' hν hν' hne => ?_
  obtain ⟨n, hn, e⟩ := node_cell hm hν
  obtain ⟨n', hn', e'⟩ := node_cell hm hν'
  have h1 : n ≠ n' := by
    rintro rfl
    have h2 : dsk '' V (TT.ch ν ω) = dsk '' V (TT.ch ν' ω) := e.symm.trans e'
    have hz : localCoord (TT.ch ν ω) Complex.I ∈ V (TT.ch ν ω) := ⟨_, show 0 < Complex.I.im by simp, rfl⟩
    have h3 : dsk (localCoord (TT.ch ν ω) Complex.I) ∈ dsk '' V (TT.ch ν' ω) := h2 ▸ ⟨_, hz, rfl⟩
    obtain ⟨w, hw, e3⟩ := h3
    have := hdsk.2.injOn ((tt_ok.gd ν' ω).V_sub hw) ((tt_ok.gd ν ω).V_sub hz) e3
    exact disjoint_left.1 (lf_disj hν hν' hne) hz (this ▸ hw)
  have h2 := hB.1 n n' hn hn' h1
  rw [closure_node e, closure_node e'] at h2
  exact disjoint_left.2 fun z hz hz' => disjoint_left.1 h2 ⟨z, hz, rfl⟩ ⟨z, hz', rfl⟩

/-- The points of `[a,b]` at the node `K` lie on final cells outside `K`, all this in the first four generations. -/
def GG (K : Nd) (a b : ℚ) (ω : Om) : Prop :=
  (ω ∈ TT.ex K ∧ tl NN K) ∧ ∀ x ∈ Icc (a : ℝ) b, ∃ L : Nd, L.length = 4 ∧ L ≠ K ∧ Lf ω L ∧
    TT.ch K ω (realPt x) ∈ CC L ω

theorem gg_rs {K : Nd} (hK : K.length = 4) {a b : ℚ} (ω : Om) : GG K a b (rs K.length ω) ↔ GG K a b ω := by
  have key : ∀ ν : Nd, ν.length = 4 → TT.ch ν (rs K.length ω) = TT.ch ν ω ∧
      (rs K.length ω ∈ TT.ex ν ↔ ω ∈ TT.ex ν) := fun ν hν =>
    agree fun κ hκ => ite_eq_left (by omega)
  obtain ⟨k1, k2⟩ := key K hK
  have hL : ∀ (x : ℝ) (L : Nd), (L.length = 4 ∧ L ≠ K ∧ Lf (rs K.length ω) L ∧
      TT.ch K (rs K.length ω) (realPt x) ∈ CC L (rs K.length ω)) ↔ (L.length = 4 ∧ L ≠ K ∧ Lf ω L ∧
      TT.ch K ω (realPt x) ∈ CC L ω) := fun x L => by
    refine and_congr_right fun h4 => ?_
    obtain ⟨l1, l2⟩ := key L h4
    unfold CC Lf bd
    rw [k1, l1, l2]
  unfold GG
  rw [k2]
  simp only [hL]

/-- **Fubini**: below a node `K` with the value 0 no final cell touches `[a,b]`; the node is a fresh copy. -/
theorem ae_avoid (h : S43.U6_1a) (hex : ∀ᵐ ω ∂TT.P, ∃ (K : Nd) (a b : ℚ), K.length = 4 ∧ ty0 p0 K = P0 ∧
      a < b ∧ (b : ℝ) < 0 ∧ GG K a b ω) :
    ∃ a b : ℚ, a < b ∧ (b : ℝ) < 0 ∧ ∀ᵐ η ∂TT.P, ∀ κ, Lf η κ → ∀ x ∈ Icc (a : ℝ) b, realPt x ∉ CC κ η := by
  have i1 : StandardBorelSpace Curve := MoT.S13R3.std_curve
  have key : ∀ᵐ ω ∂TT.P, ∀ (K : Nd) (a b : ℚ), K.length = 4 ∧ ty0 p0 K = P0 → GG K a b ω →
      ∀ᵐ η ∂TT.P, ∀ κ, Lf η κ → ∀ x ∈ Icc (a : ℝ) b, realPt x ∉ CC κ η := by
    refine ae_all_iff.2 fun K => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hK : K.length = 4 ∧ ty0 p0 K = P0
    swap
    · exact ae_of_all _ fun _ h' => absurd h' hK
    have h1 : ∀ᵐ ω ∂TT.P, GG K a b (rs K.length ω) → ∀ κ, Lf (sb K ω) κ → ∀ x ∈ Icc (a : ℝ) b,
        realPt x ∉ CC κ (sb K ω) := by
      filter_upwards [ae_dj h] with ω hD hG κ hκ x hx hc
      rw [gg_rs hK.1] at hG
      obtain ⟨L, hL4, hLK, hL, hLc⟩ := hG.2 x hx
      have hne : κ ≠ [] := by
        rintro rfl
        exact nlP (not_not.1 hκ.1.2).2
      have tlk : ∀ κ, tl NN κ → tl NN (κ ++ K) := fun κ => by
        induction κ with
        | nil => exact fun _ => hG.1.2
        | cons i κ ih =>
          exact fun h' => ⟨ih h'.1, (nn_iff (κ ++ K)).2 (by rw [ty_app hK.2]; exact (nn_iff κ).1 h'.2)⟩
      have h2 : Lf ω (κ ++ K) := by
        refine ⟨⟨tlk κ hκ.1.1, fun h' => ?_⟩, (sub_ex TT K ω κ).2 ⟨hG.1.1, by rw [sub_same hK.2]; exact hκ.2⟩⟩
        exact hκ.1.2 ((nn_iff κ).2 (by rw [← ty_app hK.2]; exact (nn_iff _).1 h'))
      have h3 : L ≠ κ ++ K := fun e => hne (by
        have := congrArg List.length e
        rw [List.length_append, hK.1, hL4] at this
        exact List.length_eq_zero_iff.1 (by omega))
      refine disjoint_left.1 (hD L _ hL h2 h3) hLc ?_
      rw [cc_app hK.2]; exact ⟨_, hc, rfl⟩
    have hm := measurable_rs K.length
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable (meas_sb K).aemeasurable).1 (indep_sb tt_ok K)
    have h3 : ∀ᵐ q ∂(TT.P.map (rs K.length)).prod (TT.P.map (sb K)), GG K a b q.1 → ∀ κ, Lf q.2 κ →
        ∀ x ∈ Icc (a : ℝ) b, realPt x ∉ CC κ q.2 := by
      rw [← h2]; exact ae_map_of_ae (hm.prodMk (meas_sb K)) h1
    have h4 := ae_of_ae_map hm.aemeasurable (Measure.ae_ae_of_ae_prod h3)
    have h5 := map_sb tt_ok K
    rw [sub_same hK.2] at h5
    rw [h5] at h4
    filter_upwards [h4] with ω h6 _ h7
    filter_upwards [h6] with η h8 using h8 ((gg_rs hK.1 ω).2 h7)
  obtain ⟨ω, ⟨K, a, b, h1, h2, h3, h4, h5⟩, h6⟩ := (hex.and key).exists
  exact ⟨a, b, h3, h4, h6 K a b ⟨h1, h2⟩ h5⟩

theorem ex_cons {ω : Om} {i : Ix} {μ : Nd} (h : ω ∈ TT.ex μ) (hi : ω μ ∈ (TT.S μ).ok i) : ω ∈ TT.ex (i :: μ) := ⟨h, hi⟩

/-- **Such a node exists.** -/
theorem exists_gg {ω : Om} (hG : Geo ω) : ∃ (K : Nd) (a b : ℚ), K.length = 4 ∧ ty0 p0 K = P0 ∧
      a < b ∧ (b : ℝ) < 0 ∧ GG K a b ω := by
  -- the root and its left pocket
  have S0 := hG.sg [] nlP
  obtain ⟨z1, hz1, hz1'⟩ := S0.inn
  obtain ⟨i0, o0, s0, -⟩ := S0.sides .left z1 hz1 hz1'
  have t0 : ty0 p0 [i0] = rt .right := by
    show p0.nx P0 i0.1 = _; rw [s0]; exact nx_root .right
  have l0 : ¬ p0.Leaf (ty0 p0 [i0]) := t0 ▸ nl_rt _
  obtain ⟨i1, o1, s1, -⟩ := hG.full [i0] .right l0 (t0 ▸ off_rt .right)
  set π : Nd := [i1, i0] with hπ
  have t1 : ty0 p0 π = st0 .right := by
    show p0.nx (ty0 p0 [i0]) i1.1 = _; rw [t0, s1]; exact nx_rt .right
  have l1 : ¬ p0.Leaf (ty0 p0 π) := t1 ▸ nl0 _
  have S1 := hG.sg π l1
  -- its right pocket with the fresh copy
  obtain ⟨z0, hz0, hz0'⟩ := S1.inn
  obtain ⟨i2, o2, s2, c2⟩ := S1.sides .right z0 hz0 hz0'
  have t2 : ty0 p0 (i2 :: π) = st1 .right := by
    show p0.nx (ty0 p0 π) i2.1 = _; rw [t1, s2]; exact nx0 .right
  have l2 : ¬ p0.Leaf (ty0 p0 (i2 :: π)) := t2 ▸ nl1 _
  have S2 := hG.sg _ l2
  obtain ⟨i3, o3, s3, f3⟩ := hG.full (i2 :: π) .left l2 (t2 ▸ off1 .right)
  have t3 : ty0 p0 (i3 :: i2 :: π) = P0 := by
    show p0.nx (ty0 p0 (i2 :: π)) i3.1 = _; rw [t2, s3]; exact nx1' .right
  have eπ : ω ∈ TT.ex π := ⟨⟨mem_univ _, o0⟩, o1⟩
  have tπ : tl NN π := ⟨⟨trivial, (nn_iff _).2 nlP⟩, (nn_iff _).2 l0⟩
  have g2 := (tt_ok π).gd i2 (ω π)
  have g3 := (tt_ok (i2 :: π)).gd i3 (ω (i2 :: π))
  set F : SphereMap := (TT.S π).kid i2 (ω π) ∘ (TT.S (i2 :: π)).kid i3 (ω (i2 :: π)) with hF
  have gF : Gd F := g2.comp g3
  obtain ⟨x0, hx0, hFx⟩ : ∃ x0 ∈ shore .left, F x0 ∈ half := by
    have h1 := S1.tr i2 o2 z0 c2 hz0
    rw [s2] at h1
    obtain ⟨y, hy, e⟩ := h1
    have h2 := S2.lg.own i3 o3 y (f3 hy) (s3 ▸ hy)
    rw [s3] at h2
    obtain ⟨x, hx, e'⟩ := h2
    refine ⟨x, hx, ?_⟩
    show (TT.S π).kid i2 (ω π) ((TT.S (i2 :: π)).kid i3 (ω (i2 :: π)) x) ∈ half
    rw [e', e]; exact hz0'
  have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
  obtain ⟨O, hO, hOx, hOF⟩ : ∃ O : Set Sph, IsOpen O ∧ x0 ∈ O ∧ ∀ x ∈ O, x ∈ closure half → F x ∈ half := by
    have h1 := (gF.cont x0 (Lib.N5_3Fin.shore_subset hx0)) (ho.mem_nhds hFx)
    obtain ⟨O, hO, hOx, h2⟩ := mem_nhdsWithin.1 h1
    exact ⟨O, hO, hOx, fun x hx hx' => h2 ⟨hx, hx'⟩⟩
  obtain ⟨_, hr1, x1, hx1, rfl⟩ := mem_closure_iff.1 hx0 O hO hOx
  have hx1' : x1 < 0 := by
    have : 0 < Side.sign .left * x1 := hx1
    simp only [Side.sign] at this; linarith
  have hcr : Continuous (realPt) := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hn : realPt ⁻¹' O ∩ Iio 0 ∈ 𝓝 x1 := inter_mem ((hO.preimage hcr).mem_nhds hr1) (Iio_mem_nhds hx1')
  obtain ⟨u, v, huv, huvO⟩ := mem_nhds_iff_exists_Ioo_subset.1 hn
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn huv.1
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn huv.2
  refine ⟨i3 :: i2 :: π, a, b, rfl, t3, by exact_mod_cast ha2.trans hb1,
    (huvO ⟨ha1.trans (ha2.trans hb1), hb2⟩).2, ⟨⟨⟨eπ, o2⟩, o3⟩, ⟨⟨tπ, (nn_iff _).2 l1⟩, (nn_iff _).2 l2⟩⟩, ?_⟩
  intro x hx
  have hxO := huvO ⟨ha1.trans_le hx.1, hx.2.trans_lt hb2⟩
  have hxr : realPt x ∈ Side.physicalRay .left := by
    refine ⟨x, ?_, rfl⟩
    have : x < 0 := hxO.2
    show 0 < Side.sign .left * x
    simp only [Side.sign]; linarith
  have hw : F (realPt x) ∈ half := hOF _ hxO.1 (Lib.N9_8.realPt_mem_closure_half x)
  have hwt : F (realPt x) ∈ (ω π).trace := by
    have h1 := S2.base i3 o3 (realPt x) (s3 ▸ hxr)
    rw [s3] at h1
    exact S1.arc i2 o2 _ (s2 ▸ subset_closure h1)
  -- the left pockets of the same line
  obtain ⟨i4, o4, s4, c4⟩ := S1.sides .left _ hwt hw
  have h1 := S1.tr i4 o4 _ c4 hwt
  rw [s4] at h1
  obtain ⟨v', hv, e⟩ := h1
  have t4 : ty0 p0 (i4 :: π) = st3 .right := by
    show p0.nx (ty0 p0 π) i4.1 = _; rw [t1, s4]; exact nx0' .right
  have l4 : ¬ p0.Leaf (ty0 p0 (i4 :: π)) := t4 ▸ nl3 _
  obtain ⟨i5, o5, s5, f5⟩ := hG.full (i4 :: π) .right l4 (t4 ▸ off3 .right)
  have t5 : ty0 p0 (i5 :: i4 :: π) = fin .right := by
    show p0.nx (ty0 p0 (i4 :: π)) i5.1 = _; rw [t4, s5]; exact nx3 .right
  refine ⟨i5 :: i4 :: π, rfl, fun h => ?_, ⟨⟨⟨⟨tπ, (nn_iff _).2 l1⟩, (nn_iff _).2 l4⟩, fun h => ?_⟩,
    ⟨⟨eπ, o4⟩, o5⟩⟩, ?_⟩
  · have h2 : i4 = i2 := (List.cons.inj (List.cons.inj h).2).1
    rw [h2, s2] at s4; exact absurd s4 (by simp)
  · exact (nn_iff _).1 h (t5 ▸ leaf_fin _)
  · obtain ⟨q, hq, e'⟩ := f5 hv
    refine ⟨q, hq, ?_⟩
    show TT.ch π ω ((TT.S π).kid i4 (ω π) ((TT.S (i4 :: π)).kid i5 (ω (i4 :: π)) q)) = TT.ch π ω (F (realPt x))
    rw [e', e]

theorem avoid (h : S43.U6_1a) : ∃ a b : ℚ, a < b ∧ (b : ℝ) < 0 ∧ ∀ᵐ η ∂TT.P, ∀ κ, Lf η κ →
    ∀ x ∈ Icc (a : ℝ) b, realPt x ∉ CC κ η :=
  ae_avoid h (ae_geo.mono fun _ hG => exists_gg hG)

end CriticalFK.P460
