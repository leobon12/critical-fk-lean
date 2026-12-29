import CriticalFK.P201Reads
import CriticalFK.P25Rg
import CriticalFK.S10Checks

/-! P201: "the cell of `w` has the value `v` and its closure meets the closed set `K` of the sphere":
the probability of this event is the same for all random open sets with the same two values, also after
a Möbius map of the half-plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 S10

attribute [local instance] Lib.CurveBorel.sphMetric

theorem bd_dWin : BoundedDisk dWin :=
  ⟨⟨id, onSphere_dWin ▸ round_extended_identity.1⟩, round_isJordanWindow.2⟩

/-- The cell of `w` has the value `v` and its closure meets `K`. -/
def Ev (D : Set ℂ) (m : ℂ → ℝ) (w : ℂ) (v : ℝ) (K : Set Sph) : Prop :=
  w ∈ D ∧ m w = v ∧ (closure (IGBlueprint.pt '' connectedComponentIn D w) ∩ K).Nonempty

/-- A dense sequence of the half-plane which begins with `w`. -/
structure Dq (s : ℕ → ℂ) : Prop where
  mem : ∀ i, s i ∈ H
  dense : ∀ O : Set ℂ, IsOpen O → O ⊆ H → O.Nonempty → ∃ i, s i ∈ O

theorem exists_dq {w : ℂ} (hw : w ∈ H) : ∃ s, Dq s ∧ s 0 = w := by
  have hne : Nonempty H := ⟨⟨w, hw⟩⟩
  refine ⟨fun n => match n with
    | 0 => w
    | n + 1 => (denseSeq H n : ℂ), ⟨fun i => ?_, fun O hO hOH ⟨z, hz⟩ => ?_⟩, rfl⟩
  · rcases i with _ | n
    · exact hw
    · exact (denseSeq H n).2
  · obtain ⟨n, hn⟩ := (denseRange_denseSeq H).exists_mem_open (s := (Subtype.val : H → ℂ) ⁻¹' O) (hO.preimage continuous_subtype_val)
      ⟨⟨z, hOH hz⟩, show z ∈ O from hz⟩
    exact ⟨n + 1, hn⟩

theorem near_iff {s : ℕ → ℂ} (hs : Dq s) {C : Set ℂ} (hC : IsOpen C) (hCH : C ⊆ H) {K : Set Sph}
    (hK : IsClosed K) (hne : K.Nonempty) : (closure (IGBlueprint.pt '' C) ∩ K).Nonempty ↔
      ∀ k : ℕ, ∃ j, s j ∈ C ∧ infDist (IGBlueprint.pt (s j)) K < 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨p, hp, hpK⟩ k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hp _ hε
    obtain ⟨j, hj⟩ := hs.dense (C ∩ IGBlueprint.pt ⁻¹' ball p (1 / ((k : ℝ) + 1)))
      (hC.inter (isOpen_ball.preimage OnePoint.continuous_coe)) (inter_subset_left.trans hCH)
      ⟨z, hz, by rw [mem_preimage, mem_ball, dist_comm]; exact hd⟩
    exact ⟨j, hj.1, (infDist_le_dist_of_mem hpK).trans_lt hj.2⟩
  · intro h
    have hc : IsCompact (closure (IGBlueprint.pt '' C)) := isClosed_closure.isCompact
    obtain ⟨j0, h0, -⟩ := h 0
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn ⟨_, subset_closure (mem_image_of_mem _ h0)⟩
      (continuous_infDist_pt K).continuousOn
    refine ⟨p, hp, ?_⟩
    rw [hK.mem_iff_infDist_zero hne]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) infDist_nonneg
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, h1, h2⟩ := h k
    have h3 : infDist p K ≤ infDist (IGBlueprint.pt (s j)) K := hmin (subset_closure (mem_image_of_mem _ h1))
    linarith

/-- The set of readings of the event. -/
def ES (s : ℕ → ℂ) (K : Set Sph) : Set Reading :=
  {r | r.2 0 ∧ ∀ k : ℕ, ∃ j, r.1 0 j ∧ infDist (IGBlueprint.pt (s j)) K < 1 / ((k : ℝ) + 1)}

theorem meas_r1 (i j : ℕ) : MeasurableSet {r : Reading | r.1 i j} :=
  measurableSet_setOfPred.2 ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))

theorem meas_r2 (i : ℕ) : MeasurableSet {r : Reading | r.2 i} :=
  measurableSet_setOfPred.2 ((measurable_pi_apply i).comp measurable_snd)

theorem meas_ES (s : ℕ → ℂ) (K : Set Sph) : MeasurableSet (ES s K) := by
  have e : ES s K = {r | r.2 0} ∩ ⋂ k : ℕ, ⋃ j, ({r : Reading | r.1 0 j} ∩
      {_r | infDist (IGBlueprint.pt (s j)) K < 1 / ((k : ℝ) + 1)}) := by
    ext r; simp only [ES, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
  rw [e]
  exact (meas_r2 0).inter (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun j =>
    (meas_r1 0 j).inter (MeasurableSet.const _))

/-- A Möbius map of the half-plane, as a homeomorphism of the sphere. -/
structure Mb (Ψ : Sph ≃ₜ Sph) (ψ : ℂ → ℂ) : Prop where
  conf : IsConformalBijection ψ (points hWin) (points hWin)
  coe : ∀ z ∈ H, Ψ (IGBlueprint.pt z) = IGBlueprint.pt (ψ z)

theorem Mb.refl : Mb (Homeomorph.refl Sph) id := ⟨⟨differentiableOn_id, bijOn_id _⟩, fun _ _ => rfl⟩

theorem ES_iff {Ψ : Sph ≃ₜ Sph} {ψ : ℂ → ℂ} (hΨ : Mb Ψ ψ) {s : ℕ → ℂ} (hs : Dq s) {D : Set ℂ}
    (hD : IsOpen D) (hDH : D ⊆ H) (m : ℂ → ℝ) (v : ℝ) {K : Set Sph} (hK : IsClosed K) (hne : K.Nonempty) :
    Cd (fun i => ψ (s i)) v D m ∈ ES s K ↔ Ev D m (ψ (s 0)) v (Ψ '' K) := by
  set C := connectedComponentIn D (ψ (s 0)) with hC
  have hCo : IsOpen C := hD.connectedComponentIn
  have hCH : C ⊆ H := (connectedComponentIn_subset _ _).trans hDH
  set C' := H ∩ ψ ⁻¹' C with hC'
  have hCo' : IsOpen C' := hΨ.conf.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hCo
  have e1 : Ψ '' (IGBlueprint.pt '' C') = IGBlueprint.pt '' C := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨ψ z, hz.2, (hΨ.coe z hz.1).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hΨ.conf.2.surjOn (show y ∈ points hWin from hCH hy)
      exact ⟨_, ⟨z, ⟨hz, hy⟩, rfl⟩, hΨ.coe z hz⟩
  have e2 : (closure (IGBlueprint.pt '' C) ∩ Ψ '' K).Nonempty ↔
      (closure (IGBlueprint.pt '' C') ∩ K).Nonempty := by
    rw [← e1, ← Ψ.image_closure, ← image_inter Ψ.injective, image_nonempty]
  unfold Ev
  rw [e2, near_iff hs hCo' inter_subset_left hK hne]
  show ((ψ (s 0) ∈ D ∧ m (ψ (s 0)) = v) ∧ ∀ k : ℕ, ∃ j, ψ (s j) ∈ C ∧ _) ↔ _
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k => exists_congr fun j => ?_
  exact and_congr_left fun _ => ⟨fun h => ⟨hs.mem j, h⟩, fun h => h.2⟩

section
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {a b : ℝ} {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {D' : Ω' → Set ℂ} {m' : Ω' → ℂ → ℝ}

/-- Readings along the images under a Möbius map have the same law. -/
theorem read_mb (hR : Rgn P a b D m) (hR' : Rgn P' a b D' m') (ha : 0 < a) (hb : 0 < b)
    (hab : 2 * heightGap ≤ a + b) {Ψ : Sph ≃ₜ Sph} {ψ : ℂ → ℂ} (hΨ : Mb Ψ ψ) {s : ℕ → ℂ}
    (hs : ∀ i, s i ∈ H) {v : ℝ} {S : Set Reading} (hS : MeasurableSet S) :
    P {ω | Cd s v (D ω) (m ω) ∈ S} = P' {ω | Cd (fun i => ψ (s i)) v (D' ω) (m' ω) ∈ S} := by
  obtain ⟨φ, hφ⟩ := exists_chart bd_dWin
  have hψ := Lib.N9_5Fin.comp_bij hφ hΨ.conf
  exact read_same hψ bd_dWin hφ hR hR' ha hb hab hs (fun i => hΨ.conf.2.mapsTo (hs i)) (fun _ => rfl) hS

/-- **The law of the event.** -/
theorem touch_law (hR : Rgn P a b D m) (hR' : Rgn P' a b D' m') (ha : 0 < a) (hb : 0 < b)
    (hab : 2 * heightGap ≤ a + b) {Ψ : Sph ≃ₜ Sph} {ψ : ℂ → ℂ} (hΨ : Mb Ψ ψ) {w : ℂ} (hw : w ∈ H)
    (v : ℝ) {K : Set Sph} (hK : IsClosed K) (hne : K.Nonempty) :
    P {ω | Ev (D ω) (m ω) w v K} = P' {ω | Ev (D' ω) (m' ω) (ψ w) v (Ψ '' K)} := by
  obtain ⟨s, hs, rfl⟩ := exists_dq hw
  have h := read_mb hR hR' ha hb hab hΨ hs.mem (v := v) (meas_ES s K)
  have e1 : {ω | Ev (D ω) (m ω) (s 0) v K} = {ω | Cd s v (D ω) (m ω) ∈ ES s K} := by
    ext ω
    have := (ES_iff Mb.refl hs (hR.op ω) (hR.sub ω) (m ω) v hK hne).symm
    rwa [show ((Homeomorph.refl Sph : Sph ≃ₜ Sph) '' K) = K from image_id K] at this
  have e2 : {ω | Ev (D' ω) (m' ω) (ψ (s 0)) v (Ψ '' K)} =
      {ω | Cd (fun i => ψ (s i)) v (D' ω) (m' ω) ∈ ES s K} := by
    ext ω; exact (ES_iff hΨ hs (hR'.op ω) (hR'.sub ω) (m' ω) v hK hne).symm
  rw [e1, e2, h]

end

/-- The closure of a cell. -/
theorem closure_V {f : SphereMap} (hf : Gd f) : closure (IGBlueprint.pt '' V f) = f '' closure half := by
  have e : IGBlueprint.pt '' V f = f '' half := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (hf.coe hz).2⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (hf.coe hz).2.symm⟩
  rw [e]
  refine Subset.antisymm (closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn hf.cont).isClosed) hf.cont.image_closure

theorem V_conn {f : SphereMap} (hf : Gd f) : IsPreconnected (V f) :=
  ((convex_halfSpace_im_gt 0 : Convex ℝ H).isPreconnected).image _ hf.diff.continuousOn

/-- The components of the random set of a tree are its final cells. -/
theorem cc_rg {T : Tr} {B : ℝ} (h : T.Ok B) {N : Set Nd} {ω : Om} {ν : Nd} (hν : T.bd N ω ν) {w : ℂ}
    (hw : w ∈ V (T.ch ν ω)) : connectedComponentIn (T.rg N ω) w = V (T.ch ν ω) := by
  have hsub : V (T.ch ν ω) ⊆ T.rg N ω := fun z hz => mem_iUnion.2 ⟨ν, mem_iUnion.2 ⟨hν, hz⟩⟩
  refine Subset.antisymm ?_ ((V_conn (h.gd ν ω)).subset_connectedComponentIn hw hsub)
  set R := ⋃ κ, ⋃ _ : T.bd N ω κ ∧ κ ≠ ν, V (T.ch κ ω) with hR
  have hRo : IsOpen R := isOpen_iUnion fun κ => isOpen_iUnion fun _ => (h.gd κ ω).V_open
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (h.gd ν ω).V_open hRo ?_ ?_
    ⟨w, mem_connectedComponentIn (hsub hw), hw⟩
  · refine disjoint_left.2 fun z h1 h2 => ?_
    simp only [hR, mem_iUnion] at h2
    obtain ⟨κ, ⟨h3, h4⟩, h5⟩ := h2
    exact h4 (h.bd_eq h3 hν h5 h1)
  · refine (connectedComponentIn_subset _ _).trans fun z hz => ?_
    simp only [Tr.rg, mem_iUnion] at hz
    obtain ⟨κ, h1, h2⟩ := hz
    by_cases e : κ = ν
    · exact Or.inl (e ▸ h2)
    · exact Or.inr (mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨⟨h1, e⟩, h2⟩⟩)

/-- The event for a tree. -/
theorem Ev_iff {T : Tr} {B : ℝ} (h : T.Ok B) {N : Set Nd} {ω : Om} {w : ℂ} {v : ℝ} {K : Set Sph} :
    Ev (T.rg N ω) (T.vf N ω) w v K ↔ ∃ ν, T.bd N ω ν ∧ w ∈ V (T.ch ν ω) ∧ (T.vl ν).1 = v ∧
      (T.ch ν ω '' closure half ∩ K).Nonempty := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨ν, hν, hw⟩ := h.mem_cl h1
    have hw' : w ∈ V (T.ch ν ω) := by rwa [Tr.cl_eq hν] at hw
    refine ⟨ν, hν, hw', by rw [← h.vf_eq hw]; exact h2, ?_⟩
    rwa [cc_rg h hν hw', closure_V (h.gd ν ω)] at h3
  · rintro ⟨ν, hν, hw, h2, h3⟩
    refine ⟨mem_iUnion.2 ⟨ν, mem_iUnion.2 ⟨hν, hw⟩⟩, ?_, ?_⟩
    · rw [h.vf_eq (ν := ν) (by rw [Tr.cl_eq hν]; exact hw)]; exact h2
    · rwa [cc_rg h hν hw, closure_V (h.gd ν ω)]

end CriticalFK.P201
