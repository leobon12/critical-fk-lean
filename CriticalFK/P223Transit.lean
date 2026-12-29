import CriticalFK.S11DefsExperiment
import CriticalFK.P88Fields

/-! P223: the change of the chart between two callers which agree in an open set `O`. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11 MoT MoT.Anc

abbrev cB : Set ℂ := closure IGBlueprint.D
theorem cB_eq : cB = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
theorem mem_cB {z : ℂ} : z ∈ cB ↔ ‖z‖ ≤ 1 := by rw [cB_eq, mem_closedBall_zero_iff]
theorem mem_D {z : ℂ} : z ∈ IGBlueprint.D ↔ ‖z‖ < 1 := mem_ball_zero_iff
theorem D_cB {z : ℂ} (h : z ∈ IGBlueprint.D) : z ∈ cB := subset_closure h

/-- The chart is a uniformization of the domain, injective on the closed disk. -/
def Fits (q : QuantumChart) (D : Window) : Prop :=
  (∃ R : Set Sph, pt ⁻¹' R = points D ∧ IsUniformization q.sphereMap disc R) ∧ InjOn q.embed cB

variable {q q₁ q₂ : QuantumChart} {D D₁ D₂ O : Window}

theorem embed_image {R : Set Sph} (h : IsUniformization q.sphereMap disc R) : q.embed '' IGBlueprint.D = R := by
  rw [← h.2.2.1.image_eq]
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩

theorem compact_image (q : QuantumChart) : IsCompact (q.embed '' cB) := by
  rw [cB_eq]; exact (isCompact_closedBall _ _).image q.continuous_embed

theorem closure_image (q : QuantumChart) : closure (q.embed '' IGBlueprint.D) = q.embed '' cB := by
  refine Subset.antisymm ?_ (image_closure_subset_closure_image q.continuous_embed)
  exact closure_minimal (image_mono subset_closure) (compact_image q).isClosed

theorem open_on (O : Window) : IsOpen (onSphere O) := OnePoint.isOpenEmbedding_coe.isOpenMap _ O.isOpen

theorem Fits.mem_iff (h : Fits q D) {z : ℂ} : pt z ∈ q.embed '' IGBlueprint.D ↔ z ∈ points D := by
  obtain ⟨⟨R, h1, h2⟩, -⟩ := h
  rw [embed_image h2, ← h1]; rfl

/-- In `O` the open images agree. -/
theorem same_open (h₁ : Fits q₁ D₁) (h₂ : Fits q₂ D₂) (hO : points D₁ ∩ points O = points D₂ ∩ points O)
    {p : Sph} (hp : p ∈ onSphere O) : p ∈ q₁.embed '' IGBlueprint.D ↔ p ∈ q₂.embed '' IGBlueprint.D := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [h₁.mem_iff, h₂.mem_iff]
  have := Set.ext_iff.1 hO z
  simp only [mem_inter_iff, hz, and_true] at this
  exact this

/-- In `O` the closed images agree. -/
theorem same_closed (h₁ : Fits q₁ D₁) (h₂ : Fits q₂ D₂) (hO : points D₁ ∩ points O = points D₂ ∩ points O)
    {p : Sph} (hp : p ∈ onSphere O) : p ∈ q₁.embed '' cB ↔ p ∈ q₂.embed '' cB := by
  have key : ∀ {q₁ q₂ : QuantumChart}, (∀ p ∈ onSphere O, p ∈ q₁.embed '' IGBlueprint.D → p ∈ q₂.embed '' IGBlueprint.D) →
      p ∈ q₁.embed '' cB → p ∈ q₂.embed '' cB := by
    intro q₁ q₂ h h1
    rw [← closure_image] at h1 ⊢
    rw [mem_closure_iff_nhds] at h1 ⊢
    intro N hN
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := h1 _ (inter_mem hN ((open_on O).mem_nhds hp))
    exact ⟨y, hy1, h y hy2 hy3⟩
  exact ⟨key fun p hp h => (same_open h₁ h₂ hO hp).1 h, key fun p hp h => (same_open h₁ h₂ hO hp).2 h⟩

theorem Fits.inverse_cont (h : Fits q D) : ContinuousOn q.inverse (q.embed '' cB) := by
  have hc : CompactSpace cB := isCompact_iff_compactSpace.1 (by rw [cB_eq]; exact isCompact_closedBall _ _)
  let e : cB → Sph := fun z => q.embed z
  have he : IsClosedEmbedding e := by
    refine Continuous.isClosedEmbedding (q.continuous_embed.comp continuous_subtype_val) ?_
    exact fun a b hab => Subtype.ext (h.2 a.2 b.2 hab)
  have hm : ∀ p : q.embed '' cB, q.inverse p ∈ cB ∧ q.embed (q.inverse p) = p := fun p =>
    ⟨Function.invFunOn_mem p.2, Function.invFunOn_eq p.2⟩
  rw [continuousOn_iff_continuous_restrict]
  have h1 : Continuous fun p : q.embed '' cB => (⟨q.inverse p, (hm p).1⟩ : cB) := by
    rw [he.isEmbedding.continuous_iff]
    refine continuous_subtype_val.congr fun p => ?_
    exact (hm p).2.symm
  exact continuous_subtype_val.comp h1

/-- The change of chart. -/
def transit (q₁ q₂ : QuantumChart) (z : ℂ) : ℂ := q₂.inverse (q₁.embed z)

section Two
variable (h₁ : Fits q₁ D₁) (h₂ : Fits q₂ D₂) (hO : points D₁ ∩ points O = points D₂ ∩ points O)
include h₁ h₂ hO

theorem transit_spec {z : ℂ} (hz : z ∈ cB) (hp : q₁.embed z ∈ onSphere O) :
    transit q₁ q₂ z ∈ cB ∧ q₂.embed (transit q₁ q₂ z) = q₁.embed z ∧
      (z ∈ IGBlueprint.D ↔ transit q₁ q₂ z ∈ IGBlueprint.D) := by
  have h3 : q₁.embed z ∈ q₂.embed '' cB := (same_closed h₁ h₂ hO hp).1 (mem_image_of_mem _ hz)
  have h4 : transit q₁ q₂ z ∈ cB := Function.invFunOn_mem h3
  have h5 : q₂.embed (transit q₁ q₂ z) = q₁.embed z := Function.invFunOn_eq h3
  refine ⟨h4, h5, fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw, hw'⟩ := (same_open h₁ h₂ hO hp).1 (mem_image_of_mem _ h)
    rwa [← h₂.2 (D_cB hw) h4 (hw'.trans h5.symm)]
  · obtain ⟨w, hw, hw'⟩ := (same_open h₁ h₂ hO hp).2 (h5 ▸ mem_image_of_mem _ h)
    rwa [← h₁.2 (D_cB hw) hz hw']

theorem transit_back {z : ℂ} (hz : z ∈ cB) (hp : q₁.embed z ∈ onSphere O) :
    transit q₂ q₁ (transit q₁ q₂ z) = z := by
  have h := transit_spec h₁ h₂ hO hz hp
  unfold transit at h ⊢
  rw [h.2.1]; exact q₁.inverse_embed h₁.2 hz

theorem transit_cont : ContinuousOn (transit q₁ q₂) {z | z ∈ cB ∧ q₁.embed z ∈ onSphere O} := by
  refine h₂.inverse_cont.comp q₁.continuous_embed.continuousOn fun z hz => ?_
  exact (same_closed h₁ h₂ hO hz.2).1 (mem_image_of_mem _ hz.1)

theorem transit_inj : InjOn (transit q₁ q₂) {z | z ∈ cB ∧ q₁.embed z ∈ onSphere O} := fun z hz w hw h => by
  rw [← transit_back h₁ h₂ hO hz.1 hz.2, ← transit_back h₁ h₂ hO hw.1 hw.2, h]
end Two

/-! ### The finite coordinate -/

theorem coord_eq {z : ℂ} (hp : q.embed z ∈ onSphere O) : pt (q.coord z) = q.embed z ∧ q.coord z ∈ points O := by
  obtain ⟨w, hw, h⟩ := hp
  have : q.coord z = w := by unfold QuantumChart.coord; rw [← h]; rfl
  rw [this]; exact ⟨h, hw⟩

theorem Fits.coord_diff (h : Fits q D) {z : ℂ} (hz : z ∈ IGBlueprint.D) (hp : q.embed z ≠ pole) :
    DifferentiableAt ℂ q.coord z := by
  obtain ⟨⟨R, -, h2⟩, -⟩ := h
  exact h2.2.2.2.2 z ⟨z, hz, rfl⟩ hp

theorem ne_pole {p : Sph} (hp : p ∈ onSphere O) : p ≠ pole := by
  rintro rfl; obtain ⟨w, -, h⟩ := hp; exact OnePoint.coe_ne_infty w h

/-- The disk without the preimage of infinity. -/
def offPole (q : QuantumChart) : Window := win (IGBlueprint.D \ q.poles)

theorem poles_closed (q : QuantumChart) : IGBlueprint.D \ q.poles = IGBlueprint.D ∩ q.embed ⁻¹' {pole}ᶜ := by
  ext z; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ⟨h1, h3⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 h3.2⟩

theorem points_offPole (q : QuantumChart) : points (offPole q) = IGBlueprint.D \ q.poles := by
  refine IsOpen.interior_eq ?_
  rw [poles_closed]
  exact Metric.isOpen_ball.inter (isClosed_singleton.isOpen_compl.preimage q.continuous_embed)

theorem Fits.coord_conf (h : Fits q D) : Conf q.coord (offPole q) ⊤ := by
  have h1 : ∀ z ∈ points (offPole q), z ∈ IGBlueprint.D ∧ q.embed z ≠ pole := fun z hz => by
    rw [points_offPole, poles_closed] at hz; exact hz
  refine ⟨fun z hz => (h.coord_diff (h1 z hz).1 (h1 z hz).2).differentiableWithinAt, fun z hz w hw hzw => ?_, fun _ _ => trivial⟩
  have e : ∀ {z : ℂ}, q.embed z ≠ pole → pt (q.coord z) = q.embed z := fun {z} hz => by
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hz
    unfold QuantumChart.coord; rw [← hu]; rfl
  refine h.2 (D_cB (h1 z hz).1) (D_cB (h1 w hw).1) ?_
  rw [← e (h1 z hz).2, ← e (h1 w hw).2, hzw]

end CriticalFK.P223
