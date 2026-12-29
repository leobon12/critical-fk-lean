import CriticalFK.P226Zone
import CriticalFK.P226Local
import IGBlueprint.Lib.N28_2P2Fam
import IGBlueprint.Lib.N28_2P3Cha

/-!
# P226: the change between two charts of the half-plane

`Cht φ R`: a chart of the half-plane onto `R`, injective up to the boundary. `Two`: two charts whose regions agree in the open set `V`.
`tr φ ψ`: the point of the second half-plane over the same point. `SameFld`: the two fields agree over `V`. `exists_patch`: near every
point of the closed half-plane over `V` the change of the charts is a `Patch` of `P226Zone`, increasing on the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open IGBlueprint.Lib.N72_8Fin (Loc loc_trans_conj loc_trans_eq loc_trans_real loc_trans_diff loc_trans_deriv loc_im_sign loc_trans_inj loc_trans_lift)
open QuantumZipper (Hbar)

variable {φ ψ : SphereMap} {R S V : Set Sph}

/-- A chart of the half-plane, injective up to the boundary. -/
structure Cht (φ : SphereMap) (R : Set Sph) : Prop where
  unif : IsUniformization φ half R
  cont : ContinuousOn φ (closure half)
  inj : InjOn φ (closure half)

theorem cpt_half : IsCompact (closure half) := isClosed_closure.isCompact

theorem Cht.image (h : Cht φ R) : φ '' closure half = closure R := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have h1 := ((h.cont z hz).mono subset_closure).mem_closure_image hz
    rwa [h.unif.2.2.1.image_eq] at h1
  · refine closure_minimal ?_ (cpt_half.image_of_continuousOn h.cont).isClosed
    rw [← h.unif.2.2.1.image_eq]; exact image_mono subset_closure

theorem Cht.mem_iff (h : Cht φ R) {z : Sph} (hz : z ∈ closure half) : φ z ∈ R ↔ z ∈ half := by
  constructor
  · intro h1
    obtain ⟨w, hw, h2⟩ := h.unif.2.2.1.surjOn h1
    exact h.inj (subset_closure hw) hz h2 ▸ hw
  · exact fun h1 => h.unif.2.2.1.mapsTo h1

/-- The point of the second half-plane over the same point. -/
def tr (φ ψ : SphereMap) : SphereMap := fun z => InverseOn ψ (closure half) (φ z)

/-- Two charts whose regions agree in `V`. -/
structure Two (φ ψ : SphereMap) (R S V : Set Sph) : Prop where
  A : Cht φ R
  B : Cht ψ S
  op : IsOpen V
  pole : pole ∉ V
  same : R ∩ V = S ∩ V

namespace Two

variable (h : Two φ ψ R S V)
include h

theorem symm : Two ψ φ S R V := ⟨h.B, h.A, h.op, h.pole, h.same.symm⟩

theorem ovr {z : Sph} (hz : z ∈ closure half) (hV : φ z ∈ V) : ∃ w ∈ closure half, ψ w = φ z := by
  have h1 : φ z ∈ closure R := h.A.image ▸ mem_image_of_mem _ hz
  have h2 : φ z ∈ closure (R ∩ V) := by
    rw [inter_comm]; exact h.op.inter_closure ⟨hV, h1⟩
  rw [h.same] at h2
  have h3 := closure_mono inter_subset_left h2
  rwa [← h.B.image] at h3

theorem spec {z : Sph} (hz : z ∈ closure half) (hV : φ z ∈ V) : tr φ ψ z ∈ closure half ∧ ψ (tr φ ψ z) = φ z :=
  Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ ψ x = φ z) (h.ovr hz hV)

theorem tr_eq {z w : Sph} (hz : z ∈ closure half) (hw : w ∈ closure half) (hV : φ z ∈ V) (he : ψ w = φ z) : tr φ ψ z = w := by
  obtain ⟨h1, h2⟩ := h.spec hz hV
  exact h.B.inj h1 hw (h2.trans he.symm)

theorem tr_inj : InjOn (tr φ ψ) (closure half ∩ φ ⁻¹' V) := by
  intro z hz w hw he
  refine h.A.inj hz.1 hw.1 ?_
  rw [← (h.spec hz.1 hz.2).2, he, (h.spec hw.1 hw.2).2]

theorem tr_back {z : Sph} (hz : z ∈ closure half) (hV : φ z ∈ V) : tr ψ φ (tr φ ψ z) = z := by
  obtain ⟨h1, h2⟩ := h.spec hz hV
  exact h.symm.tr_eq h1 hz (h2 ▸ hV) h2.symm

theorem tr_half {z : Sph} (hz : z ∈ closure half) (hV : φ z ∈ V) : tr φ ψ z ∈ half ↔ z ∈ half := by
  obtain ⟨h1, h2⟩ := h.spec hz hV
  rw [← h.A.mem_iff hz, ← h.B.mem_iff h1, h2]
  have h3 : φ z ∈ R ∩ V ↔ φ z ∈ S ∩ V := by rw [h.same]
  simpa [hV] using h3.symm

theorem tr_cont : ContinuousOn (tr φ ψ) (closure half ∩ φ ⁻¹' V) := by
  have h1 : IsClosedEmbedding ((closure half).domRestrict ψ) := by
    have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 cpt_half
    exact h.B.cont.domRestrict.isClosedEmbedding (injOn_iff_injective.1 h.B.inj)
  rw [continuousOn_iff_continuous_domRestrict]
  have h2 : Continuous fun z : (closure half ∩ φ ⁻¹' V : Set Sph) => (⟨tr φ ψ z, (h.spec z.2.1 z.2.2).1⟩ : closure half) := by
    rw [h1.isEmbedding.continuous_iff]
    have h3 : (closure half).domRestrict ψ ∘ (fun z : (closure half ∩ φ ⁻¹' V : Set Sph) => (⟨tr φ ψ z, (h.spec z.2.1 z.2.2).1⟩ : closure half)) =
        (closure half ∩ φ ⁻¹' V).domRestrict φ := funext fun z => (h.spec z.2.1 z.2.2).2
    rw [h3]; exact (h.A.cont.mono inter_subset_left).domRestrict
  exact continuous_subtype_val.comp h2

end Two

/-- The change of the charts in the plane. -/
def ch (φ ψ : SphereMap) (z : ℂ) : ℂ := value (tr φ ψ (pt z))

/-- The two fields agree over `V`. -/
def SameFld (φ ψ : SphereMap) (V : Set Sph) (gA gB : HField) : Prop :=
  ∀ W : Window, points W ⊆ H → (∀ z ∈ points W, φ (pt z) ∈ V) → restrictField W gA = pullAdd W (ch φ ψ) (fun _ => 0) gB

theorem Two.ch_spec (h : Two φ ψ R S V) {z : ℂ} (hz : z ∈ Hbar) (hV : φ (pt z) ∈ V) (hp : tr φ ψ (pt z) ≠ IGBlueprint.pole) :
    pt (ch φ ψ z) = tr φ ψ (pt z) ∧ ch φ ψ z ∈ Hbar := by
  have h1 := N17_2Chart.pt_value hp
  exact ⟨h1, N1_1.mem_closure_half (by change pt (value (tr φ ψ (pt z))) ∈ _; rw [h1]; exact (h.spec (N27_4Fin.pt_bar hz) hV).1)⟩

theorem pt_half {z : ℂ} : pt z ∈ half ↔ z ∈ H := by
  constructor
  · rintro ⟨w, hw, e⟩; exact OnePoint.coe_injective e ▸ hw
  · exact fun h => ⟨z, h, rfl⟩

theorem Two.ne_pole (h : Two φ ψ R S V) {z : ℂ} (hz : z ∈ H) (hV : φ (pt z) ∈ V) : tr φ ψ (pt z) ≠ IGBlueprint.pole := fun e => by
  obtain ⟨w, -, hw⟩ := (h.tr_half (N27_4Fin.pt_bar (H_sub hz)) hV).2 (pt_half.2 hz)
  rw [e] at hw; exact OnePoint.coe_ne_infty w hw

theorem Two.ch_up (h : Two φ ψ R S V) {z : ℂ} (hz : z ∈ H) (hV : φ (pt z) ∈ V) : ch φ ψ z ∈ H := by
  rw [← pt_half, (h.ch_spec (H_sub hz) hV (h.ne_pole hz hV)).1]
  exact (h.tr_half (N27_4Fin.pt_bar (H_sub hz)) hV).2 (pt_half.2 hz)

/-- The set over `V` in the open half-plane. -/
theorem Two.open_over (h : Two φ ψ R S V) : IsOpen {z : ℂ | z ∈ H ∧ φ (pt z) ∈ V} := by
  have h1 : ContinuousOn (fun z : ℂ => φ (pt z)) H :=
    h.A.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => N27_4Fin.pt_bar (H_sub hz)
  exact h1.isOpen_inter_preimage isOpen_uh h.op

theorem coord_conf {φ : SphereMap} {R V : Set Sph} (h : Cht φ R) (hp : pole ∉ V) :
    DifferentiableOn ℂ (localCoord φ) {z : ℂ | z ∈ H ∧ φ (pt z) ∈ V} ∧ InjOn (localCoord φ) {z : ℂ | z ∈ H ∧ φ (pt z) ∈ V} := by
  constructor
  · exact fun z hz => (h.unif.2.2.2.2 z (pt_half.2 hz.1) fun e => hp (e ▸ hz.2)).differentiableWithinAt
  · intro z hz w hw he
    have h1 : ∀ {z : ℂ}, φ (pt z) ∈ V → pt (localCoord φ z) = φ (pt z) := fun hz => N17_2Chart.pt_value fun e => hp (e ▸ hz)
    exact OnePoint.coe_injective (h.inj (N27_4Fin.pt_bar (H_sub hz.1)) (N27_4Fin.pt_bar (H_sub hw.1)) ((h1 hz.2).symm.trans ((congrArg pt he).trans (h1 hw.2))))

/-- **The change of the charts is conformal over `V`.** -/
theorem Two.ch_diff (h : Two φ ψ R S V) : DifferentiableOn ℂ (ch φ ψ) {z : ℂ | z ∈ H ∧ φ (pt z) ∈ V} := by
  obtain ⟨a1, a2⟩ := coord_conf h.A h.pole
  obtain ⟨b1, b2⟩ := coord_conf h.B h.pole
  set E := {z : ℂ | z ∈ H ∧ ψ (pt z) ∈ V} with hE
  have hEo : IsOpen E := h.symm.open_over
  have hinv := InteractingSLE.isConformalBijection_invFunOn hEo (g := localCoord ψ) (D := E)
    ⟨b1, b2.bijOn_image⟩
  have hm : ∀ z ∈ {z : ℂ | z ∈ H ∧ φ (pt z) ∈ V}, ch φ ψ z ∈ E ∧ localCoord ψ (ch φ ψ z) = localCoord φ z := fun z hz => by
    have h1 := (h.ch_spec (H_sub hz.1) hz.2 (h.ne_pole hz.1 hz.2)).1
    have h2 := (h.spec (N27_4Fin.pt_bar (H_sub hz.1)) hz.2).2
    have h3 : ψ (pt (ch φ ψ z)) = φ (pt z) := by rw [h1, h2]
    exact ⟨⟨h.ch_up hz.1 hz.2, h3 ▸ hz.2⟩, congrArg value h3⟩
  have ho : IsOpen (localCoord ψ '' E) := SmallGammaGeodesics.CC.isOpen_image_conf hEo b1 b2
  intro z hz
  obtain ⟨h1, h2⟩ := hm z hz
  have h3 : DifferentiableAt ℂ (Function.invFunOn (localCoord ψ) E) (localCoord φ z) :=
    hinv.1.differentiableAt (ho.mem_nhds (h2 ▸ mem_image_of_mem _ h1))
  refine ((h3.comp z (a1.differentiableAt (h.open_over.mem_nhds hz))).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [h.open_over.mem_nhds hz] with w hw
  obtain ⟨h4, h5⟩ := hm w hw
  show _ = Function.invFunOn (localCoord ψ) E (localCoord φ w)
  rw [← h5]
  exact (b2.leftInvOn_invFunOn h4).symm

theorem Two.ch_inj (h : Two φ ψ R S V) : InjOn (ch φ ψ) {z : ℂ | z ∈ H ∧ φ (pt z) ∈ V} := by
  intro z hz w hw he
  have h1 : ∀ {z : ℂ}, z ∈ {z : ℂ | z ∈ H ∧ φ (pt z) ∈ V} → pt (ch φ ψ z) = tr φ ψ (pt z) := fun hz =>
    (h.ch_spec (H_sub hz.1) hz.2 (h.ne_pole hz.1 hz.2)).1
  exact OnePoint.coe_injective (h.tr_inj ⟨N27_4Fin.pt_bar (H_sub hz.1), hz.2⟩ ⟨N27_4Fin.pt_bar (H_sub hw.1), hw.2⟩
    ((h1 hz).symm.trans ((congrArg pt he).trans (h1 hw))))

/-- **The patch near a point over `V`.** -/
theorem Two.exists_patch (h : Two φ ψ R S V) {gA gB : HField} (hg : SameFld φ ψ V gA gB) {a₀ : ℂ} (ha : a₀ ∈ Hbar) (hV : φ (pt a₀) ∈ V)
    (hp : tr φ ψ (pt a₀) ≠ IGBlueprint.pole) {r : ℝ} (hr : 0 < r) : ∃ ρ > 0, ρ ≤ r ∧ ∃ M η, Patch M η a₀ ρ ∧
      restrictField (upWin (isOpen_ball (x := a₀) (ε := ρ))) gA = coordField (upWin isOpen_ball) M η (chi 4) gB ∧
      (∀ z ∈ ball a₀ ρ, z ∈ Hbar → φ (pt z) ∈ V ∧ M z ∈ Hbar ∧ pt (M z) = tr φ ψ (pt z) ∧ ψ (pt (M z)) = φ (pt z)) ∧
      ∀ x y : ℝ, (x : ℂ) ∈ ball a₀ ρ → (y : ℂ) ∈ ball a₀ ρ → x < y → (M x).re < (M y).re := by
  -- a ball over `V` without the pole
  have hcf : ContinuousOn (fun z : ℂ => φ (pt z)) Hbar := h.A.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => N27_4Fin.pt_bar hz
  have hfold : fold a₀ = a₀ := fold_of ha
  obtain ⟨ε₁, hε₁, h1⟩ : ∃ ε > 0, ∀ z ∈ ball a₀ ε, z ∈ Hbar → φ (pt z) ∈ V := by
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((hcf a₀ ha).preimage_mem_nhdsWithin (h.op.mem_nhds hV))
    exact ⟨ε, hε, fun z hz hz' => h1 ⟨hz, hz'⟩⟩
  have hct : ContinuousWithinAt (fun z : ℂ => tr φ ψ (pt z)) (ball a₀ ε₁ ∩ Hbar) a₀ :=
    (h.tr_cont _ ⟨N27_4Fin.pt_bar ha, hV⟩).comp OnePoint.continuous_coe.continuousWithinAt
      fun z hz => ⟨N27_4Fin.pt_bar hz.2, h1 z hz.1 hz.2⟩
  obtain ⟨ε₂, hε₂, h2⟩ : ∃ ε > 0, ∀ z ∈ ball a₀ ε, z ∈ ball a₀ ε₁ ∩ Hbar → tr φ ψ (pt z) ≠ IGBlueprint.pole := by
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hct.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds hp))
    exact ⟨ε, hε, fun z hz hz' => h2 ⟨hz, hz'⟩⟩
  set ρ := min r (min ε₁ ε₂) with hρ
  have hρ0 : 0 < ρ := lt_min hr (lt_min hε₁ hε₂)
  have b1 : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → φ (pt z) ∈ V ∧ tr φ ψ (pt z) ≠ IGBlueprint.pole := fun z hz hz' => by
    have h3 := ball_subset_ball ((min_le_right r _).trans (min_le_left ε₁ ε₂)) hz
    exact ⟨h1 z h3 hz', h2 z (ball_subset_ball ((min_le_right r _).trans (min_le_right ε₁ ε₂)) hz) ⟨h3, hz'⟩⟩
  have b2 : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → pt (ch φ ψ z) = tr φ ψ (pt z) ∧ ch φ ψ z ∈ Hbar := fun z hz hz' =>
    h.ch_spec hz' (b1 z hz hz').1 (b1 z hz hz').2
  -- the symmetric zone
  set U : Set ℂ := fold ⁻¹' ball a₀ ρ with hU
  have hUo : IsOpen U := isOpen_ball.preimage continuous_fold
  have hUb : ∀ z ∈ U, z ∈ Hbar → z ∈ ball a₀ ρ := fun z hz hz' => by
    have : fold z ∈ ball a₀ ρ := hz
    rwa [fold_of hz'] at this
  have hbU : ball a₀ ρ ⊆ U := fun z hz => by
    show fold z ∈ ball a₀ ρ
    have := fold_dist z a₀
    rw [hfold] at this
    exact this.trans_lt hz
  have hUH : U ∩ H = ball a₀ ρ ∩ H := by
    ext z; exact ⟨fun hz => ⟨hUb z hz.1 (H_sub hz.2), hz.2⟩, fun hz => ⟨hbU hz.1, hz.2⟩⟩
  have hsub : U ∩ H ⊆ {z : ℂ | z ∈ H ∧ φ (pt z) ∈ V} := fun z hz => ⟨hz.2, (b1 z (hUb z hz.1 (H_sub hz.2)) (H_sub hz.2)).1⟩
  have hoU : IsOpen (U ∩ H) := hUo.inter isOpen_uh
  obtain ⟨β, hβ⟩ : ∃ β, Lift (U ∩ H) (ch φ ψ) β := by
    have hd := h.ch_diff.mono hsub
    have hne : ∀ z ∈ U ∩ H, deriv (ch φ ψ) z ≠ 0 := fun z hz =>
      QuantumZipper.CA.deriv_ne_zero_of_injOn hoU hd (h.ch_inj.mono hsub) hz
    have hcv : Convex ℝ (U ∩ H) := by rw [hUH]; exact (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
    have hnem : (U ∩ H).Nonempty := by
      have := half_ne a₀ hρ0
      rw [hfold] at this; rwa [hUH]
    obtain ⟨ℓ, l1, l2⟩ := N29_5Fin.exists_log_convex hcv hoU hnem (hd.deriv hoU).continuousOn hne
    refine ⟨fun z => (ℓ z).im, Complex.continuous_im.comp_continuousOn l1, fun z hz => ⟨hne z hz, ?_⟩⟩
    rw [← l2 z hz, Complex.norm_exp]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hL : Loc (ch φ ψ) β U := by
    refine ⟨?_, h.ch_diff.mono hsub, h.ch_inj.mono hsub, hβ⟩
    intro z hz
    have hz' := hUb z hz.1 hz.2
    have h3 : ContinuousAt value (tr φ ψ (pt z)) := by
      rw [← (b2 z hz' hz.2).1]; exact N59_2Fin.continuousAt_value
    refine ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => tr φ ψ (pt z)) h3 ?_
    exact (h.tr_cont _ ⟨N27_4Fin.pt_bar hz.2, (b1 z hz' hz.2).1⟩).comp OnePoint.continuous_coe.continuousWithinAt
      fun w hw => ⟨N27_4Fin.pt_bar hw.2, (b1 w (hUb w hw.1 hw.2) hw.2).1⟩
  have hI := N28_2P2.plate_id
  have hO : Over (ch φ ψ) (fun z => z) U := by
    refine ⟨hUo, fun z hz => ?_, fun z hz h' => ⟨_, h.ch_up h' (hsub ⟨hz, h'⟩).2, rfl⟩, fun x hx => ?_⟩
    · show fold (conj z) ∈ ball a₀ ρ
      rw [fold_conj]; exact hz
    · rintro ⟨w, hw, e⟩
      have hx' := hUb _ hx (real_mem x)
      have e' : w = ch φ ψ x := e
      rw [e'] at hw
      have h3 := pt_half.2 hw
      rw [(b2 _ hx' (real_mem x)).1, h.tr_half (N27_4Fin.pt_bar (real_mem x)) (b1 _ hx' (real_mem x)).1, pt_half] at h3
      have h4 : (0 : ℝ) < ((x : ℝ) : ℂ).im := h3
      rw [Complex.ofReal_im] at h4; exact lt_irrefl _ h4
  set M := N59_1Fin.trans (ch φ ψ) (fun z => z) with hM
  have hMe : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → M z = ch φ ψ z := fun z hz hz' => loc_trans_eq hL hI hO (hbU hz) hz'
  have hd := loc_trans_diff hL hI hO
  have hlift : Lift (ball a₀ ρ ∩ H) M fun z => β z - 0 := by have := loc_trans_lift hL hI hO; rwa [hUH] at this
  refine ⟨ρ, hρ0, min_le_left _ _, M, fun z => β z - 0, ⟨hd.mono hbU, (loc_trans_inj hL hI hO).mono hbU,
    fun z hz hz' => (loc_im_sign hL hI hO (hbU hz)).1.1 hz', fun x hx => loc_trans_real hL hI hO (hbU hx), hlift⟩, ?_, fun z hz hz' => ?_, ?_⟩
  · rw [hg (upWin isOpen_ball) (fun z hz => hz.2) fun z hz => (b1 z hz.1 (H_sub hz.2)).1]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => (hMe z hz.1 (H_sub hz.2)).symm) fun z _ => ?_
    simp only [chi_four, neg_zero, zero_mul]
  · obtain ⟨h3, h4⟩ := b2 z hz hz'
    refine ⟨(b1 z hz hz').1, hMe z hz hz' ▸ h4, by rw [hMe z hz hz', h3], ?_⟩
    rw [hMe z hz hz', h3]; exact (h.spec (N27_4Fin.pt_bar hz') (b1 z hz hz').1).2
  · intro x y hx hy hxy
    have hseg : ∀ t ∈ Icc x y, (t : ℂ) ∈ ball a₀ ρ := fun t ht => by
      have h3 : (t : ℂ) ∈ segment ℝ (x : ℂ) (y : ℂ) := by
        have := mem_image_of_mem Complex.ofRealCLM.toLinearMap.toAffineMap ((segment_eq_Icc hxy.le).symm ▸ ht)
        rw [image_segment] at this; exact this
      exact (convex_ball a₀ ρ).segment_subset hx hy h3
    have hdr : ∀ t ∈ Icc x y, HasDerivAt (fun t : ℝ => (M t).re) (deriv M t).re t := fun t ht =>
      ((hd.differentiableAt (hUo.mem_nhds (hbU (hseg t ht)))).hasDerivAt).real_of_complex
    refine strictMonoOn_of_deriv_pos (convex_Icc x y) (fun t ht => (hdr t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
      ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy
    rw [interior_Icc] at ht
    have ht' := Ioo_subset_Icc_self ht
    rw [(hdr t ht').deriv]
    exact (Complex.pos_iff.1 (loc_trans_deriv hL hI hO (hbU (hseg t ht')))).1

end CriticalFK.P226
