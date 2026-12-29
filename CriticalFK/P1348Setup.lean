import CriticalFK.P1348Cross
import CriticalFK.P1348Fibres
import CriticalFK.P1207Half
import CriticalFK.P1210Base
import CriticalFK.P1211Value
import CriticalFK.P1086Carpet
import CriticalFK.P1139Bdry

/-! P1348, 9: a component of the recorded open set is one side of one child; and almost every
fibre over the base record of an experiment `P1207.Half` is a `Fib`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1348
open S10 P801 P1018 P1065 P1207 P1210 P1211 P209 MoT.S05M2

/-- A side is connected in the plane. -/
theorem side_plane {X : S10.Wall} (hX : X.Valid) (u : Side) :
    IsConnected (points (sideWindow X u)) := by
  refine ⟨P202.sideWindow_nonempty hX u, ?_⟩
  rw [P206.points_side]
  refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isPreconnected_image.1 ?_
  have h := minus_pole (sides hX u).openA (sides hX u).connA.isPreconnected
  rw [← P1086.image_preimage_pt] at h
  exact h

/-- **A cell of the recorded open set is a side of a child.** -/
theorem cel_child {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : S10.Wall}
    (hW : Occurs S W) {s : Side} {n : ℕ} {X : S10.Wall} {u : Side} (hX : ChildAt S W s n X u)
    {i : ℕ} (hi : Lead rationalPoint (childWindow S W s) i)
    (hz : pt (rationalPoint i) ∈ X.side u) : cel (childWindow S W s) i = sideWindow X u := by
  have hXv := (hS.1 X ⟨n, hX.1⟩).1
  rw [cel_of hi]
  refine TopologicalSpace.Opens.ext (Subset.antisymm ?_ ?_)
  · show points (cpt (childWindow S W s) (rationalPoint i)) ⊆ points (sideWindow X u)
    set C := points (cpt (childWindow S W s) (rationalPoint i)) with hC
    have h1 : IsPreconnected (pt '' C) :=
      isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
    have h2 : pt '' C ⊆ P1211.region S W s := by
      rintro _ ⟨z, hz, rfl⟩
      have h3 := cpt_sub _ _ hz
      rw [points_child hS] at h3
      exact h3
    have h4 : rationalPoint i ∈ C := mem_cpt hi.1
    obtain ⟨m, Y, v, hY, hsub⟩ := in_one hS hW h1 ⟨_, _, h4, rfl⟩ h2
    obtain ⟨rfl, rfl, -⟩ := child_unique hS hW hX hY hz (hsub ⟨_, h4, rfl⟩)
    rw [P206.points_side]
    exact fun z hz => hsub ⟨z, hz, rfl⟩
  · refine (side_plane hXv u).isPreconnected.subset_connectedComponentIn ?_ ?_
    · rw [P206.points_side]; exact hz
    · rw [points_child hS, P206.points_side]
      exact fun z hz => ⟨n, X, u, hX, hz⟩

theorem lead_child {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : S10.Wall} {s : Side}
    {i : ℕ} (hi : Lead rationalPoint (childWindow S W s) i) :
    ∃ n X u, ChildAt S W s n X u ∧ pt (rationalPoint i) ∈ X.side u := by
  have h := hi.1
  rw [points_child hS] at h
  exact h

/-- The height function has one value on every cell. -/
theorem value_cel {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : S10.Wall}
    (hW : Occurs S W) {s : Side} {κ : ℕ → ℝ} {c : ℝ}
    (hκ : ∀ n X, S n = some X → DirectChild S W s X →
      κ n = c + 2 * heightGap ∨ κ n = c - 2 * heightGap)
    {i : ℕ} (hi : Lead rationalPoint (childWindow S W s) i) :
    ∃ l, (l = c - 2 * heightGap ∨ l = c + 2 * heightGap) ∧
      ∀ z ∈ points (cel (childWindow S W s) i), childValue S W s κ c z = l := by
  obtain ⟨n, X, u, hX, hz⟩ := lead_child hS hi
  refine ⟨κ n, (hκ n X hX.1 hX.2.1).symm, fun z h => ?_⟩
  rw [cel_child hS hW hX hi hz, P206.points_side] at h
  exact value_cell hS hW hX h

section Half
variable {a : ST3.Sphere} {ρ : Measure WallSample} {s : Side}

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel

/-- The base event: the marked wall has level `l` and its side avoids the root. -/
def baseEvent (a : ST3.Sphere) (H : Half ρ s) (l : ℤ) : Set WallSample :=
  H.B ∩ {x | a ∉ (H.wall x).side s ∧ (H.wall x).level = l}

theorem measurableSet_avoid (a : ST3.Sphere) (s : Side) :
    MeasurableSet {W : S10.Wall | a ∉ W.side s} := by
  cases a using OnePoint.rec with
  | infty => exact (P1139.measurableSet_pole_side s).compl
  | coe q => exact (P209.measurableSet_side q s).compl

theorem m_baseEvent (H : Half ρ s) (l : ℤ) : MeasurableSet[H.𝓑] (baseEvent a H l) := by
  have h1 : MeasurableSet {W : S10.Wall | a ∉ W.side s ∧ W.level = l} :=
    (measurableSet_avoid a s).inter (P209.measurable_level (measurableSet_singleton l))
  exact @MeasurableSet.inter _ H.𝓑 _ _ H.mB (H.mwall h1)

/-- What is known in one fibre over the base record, on the base event. -/
structure Nice (a : ST3.Sphere) (H : Half ρ s) (l : ℤ) (Q : Measure WallSample) (W : S10.Wall) :
    Prop where
  prob : IsProbabilityMeasure Q
  full : ∀ᵐ x ∂Q, x ∈ baseEvent a H l
  wall : ∀ᵐ x ∂Q, H.wall x = W
  valid : W.Valid
  off : pole ∉ W.loop.trace
  chars : ∃ m : PlaneField, ∀ φ : PlaneTest, ∫ x, cis (H.K x φ) ∂Q =
    charGaussian (m φ) (greenCov (points (sideWindow W s)) φ φ)
  fib : Fib H.𝓒 Q (sideWindow W s) (sideHeight (integerHeight l) s) H.K H.gC H.OC
    fun x => childValue x.2 (H.wall x) s (H.κ x) ((H.wall x).datum s)

/-- **Almost every fibre is empty or nice.** -/
theorem half_fibres [IsProbabilityMeasure ρ] (hρ : RootLaw a ρ)
    (hp : ∀ᵐ x ∂ρ, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace) (H : Half ρ s) (l : ℤ)
    {κ : WallSample → Measure WallSample} (hκ : Fibres H.𝓑 ρ κ) :
    ∀ᵐ x ∂ρ, κ x (baseEvent a H l) = 0 ∨ ∃ W, Nice a H l (κ x) W := by
  have hle : H.𝓑 ≤ Prod.instMeasurableSpace := H.le.trans H.leC
  have hvalid : ∀ᵐ x ∂ρ, x ∈ H.B → (H.wall x).Valid := hρ.valid.mono fun x hx hB =>
    (hx.1 _ (H.occurs x hB)).1
  have hAB : ∀ᵐ x ∂ρ, x ∈ H.B → Lib.N22_1Fin.Anch (sideWindow (H.wall x) s) :=
    hvalid.mono fun x hx hB => anch_of_le (P206.side_admissible (hx hB) s) le_rfl
  have hAC : ∀ᵐ x ∂ρ, x ∈ H.B → Lib.N22_1Fin.Anch (H.OC x) := by
    filter_upwards [hvalid, H.layer] with x h1 h2 hB
    rw [(h2 hB).1]
    exact anch_of_le (P206.side_admissible (h1 hB) s) (childWindow_le _ _ _)
  have RB : FullRecordOn H.𝓑 ρ ⊤ H.B H.K H.gB fun x => sideWindow (H.wall x) s :=
    ⟨hle, H.mK, H.mgB, (P206.measurable_sideWindow s).comp H.mwall, H.mB,
      ae_of_all _ fun _ _ => le_top, H.condB⟩
  have RC : FullRecordOn H.𝓒 ρ ⊤ H.B H.K H.gC H.OC :=
    ⟨H.leC, H.mK, H.mgC, H.mOC, H.le _ H.mB, ae_of_all _ fun _ _ => le_top, H.condC⟩
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty PlaneField := ⟨0⟩
  have : Nonempty S10.Wall := ⟨defaultWall⟩
  filter_upwards [hκ.frozen, record_fibre H.𝓑 H.𝓑 hκ le_rfl H.genB RB hAB,
    record_fibre H.𝓑 H.𝓒 hκ H.le H.genC RC hAC, hκ.ae _ hρ.valid, hκ.ae _ hp,
    hκ.ae _ H.layer, hκ.ae _ H.mean] with x hf rB rC hv hpo hl hm
  rcases hf _ (m_baseEvent (a := a) H l) with h0 | h1
  · exact Or.inl h0
  have hQ := hκ.prob x
  have hE : ∀ᵐ y ∂κ x, y ∈ baseEvent a H l :=
    (prob_compl_eq_zero_iff (hle _ (m_baseEvent H l))).2 h1
  have hB : ∀ᵐ y ∂κ x, y ∈ H.B := hE.mono fun y hy => hy.1
  obtain ⟨W, hW⟩ := const_of_frozen hle hf H.mwall
  obtain ⟨m, hmW⟩ := const_of_frozen hle hf H.mgB
  obtain ⟨y₀, hy0, hy1, hy2, hy3⟩ := (hE.and (hW.and (hv.and hpo))).exists
  have hWo : Occurs y₀.2 W := hy1 ▸ H.occurs y₀ hy0.1
  have hWv : W.Valid := (hy2.1 W hWo).1
  have hdat : W.datum s = sideHeight (integerHeight l) s := by
    have h : W.level = l := hy1 ▸ hy0.2.2
    rw [Wall.datum, h]
  have hall : ∀ (f : WallSample → ℂ) , ∫ y in H.B, f y ∂κ x = ∫ y, f y ∂κ x := fun f => by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero
      (hB.mono fun y hy hn => (hn hy).elim)]
  have hchars : ∀ φ : PlaneTest, ∫ y, cis (H.K y φ) ∂κ x =
      charGaussian (m φ) (greenCov (points (sideWindow W s)) φ φ) := fun φ => by
    have h2 := rB.cond H.B H.mB subset_rfl φ
    rw [hall, hall] at h2
    rw [h2]
    have h3 : (fun y => charGaussian (H.gB y φ)
        (greenCov (points (sideWindow (H.wall y) s)) φ φ)) =ᵐ[κ x]
        fun _ => charGaussian (m φ) (greenCov (points (sideWindow W s)) φ φ) := by
      filter_upwards [hW, hmW] with y e1 e2
      rw [e1, e2]
    rw [integral_congr_ae h3, integral_const, probReal_univ, one_smul]
  refine Or.inr ⟨W, hQ, hE, hW, hWv, hy3 W hWo, ⟨m, hchars⟩, ?_⟩
  refine ⟨hQ, H.leC, H.mK, H.mgC, H.mOC, P202.side_dirichlet hWv (hy3 W hWo) s, fun φ hφ => ?_,
    fun E hE φ => ?_, ?_⟩
  · obtain ⟨y, hy, e1, e2, e3⟩ := (hB.and (hW.and (hmW.and hm))).exists
    have h4 := (e3 hy φ (by rw [e1]; exact hφ)).1
    rw [e1, e2, hdat] at h4
    rw [hchars, h4]
  · have hset : (E ∩ H.B : Set WallSample) =ᵐ[κ x] E :=
      hB.mono fun y hy => propext ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
    have h2 := rC.cond (E ∩ H.B) (@MeasurableSet.inter _ H.𝓒 _ _ hE (H.le _ H.mB))
      inter_subset_right φ
    rwa [setIntegral_congr_set hset, setIntegral_congr_set hset] at h2
  · filter_upwards [hB, hW, hv, hpo, hl, hm] with y h1 h2 h3 h4 h5 h6
    obtain ⟨e1, e2, e3⟩ := h5 h1
    have hoc := H.occurs y h1
    rw [h2] at e1 e2 e3 hoc
    have h7 := h6 h1
    rw [h2] at h7
    simp only [h2]
    rw [e1]
    refine ⟨childWindow_le _ _ _, e2, child_compl h3 h4 hoc s, fun φ hφ => (h7 φ hφ).2,
      fun i hi => ?_⟩
    rw [← hdat]
    exact value_cel h3 hoc e3 hi

end Half
end CriticalFK.P1348
