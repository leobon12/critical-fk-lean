import CriticalFK.P87Critical
import CriticalFK.P88Main

/-! P223: the critical boundary measure of ONE good field in ONE chart. The charts below
depend on the sample, so all statements are about a fixed field; the good event is one event. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P223
open S04 P87
open MoT.S03A2 hiding AreaGood
open MoT.Sk03

/-- The parameters of the one deterministic sequence. -/
def par (n : ℕ) : ℝ := S01.nearParameter (boundarySubsequence n)

theorem sub_mono : StrictMono boundarySubsequence := by
  unfold boundarySubsequence
  split_ifs with h
  · exact h.choose_spec.1
  · exact strictMono_id

theorem par_mem (n : ℕ) : par n ∈ Ioo (0:ℝ) 2 := near_mem _
theorem par_tendsto : Tendsto par atTop (𝓝 2) :=
  P47.nearParameter_tendsto.comp sub_mono.tendsto_atTop

variable {U V : Window}

/-- The limit along the sequence exists, and every parameter is good. -/
structure CritGood (J : Set ℝ) (h : Fld U) : Prop where
  lim : ∃ μ, BoundarySequenceLimit J par h μ
  edge : ∀ n, EdgeGood (par n) J h

theorem CritGood.spec {J : Set ℝ} {h : Fld U} (H : CritGood J h) :
    BoundarySequenceLimit J par h (boundaryCritical U J h) := by
  have h1 : ∃ μ, BoundarySequenceLimit J (fun n => S01.nearParameter (boundarySubsequence n)) h μ := H.lim
  unfold boundaryCritical
  rw [dite_eq_left h1]
  exact h1.choose_spec

theorem crit_ae (hu : U4_2_local_chaos) {J : Set ℝ} (hJ : FlatEdge U J) (hne : J.Nonempty)
    {P : Measure (Fld U)} (hP : IsProbabilityMeasure P) (hL : LocGFFEdge U J P) :
    ∀ᵐ h ∂P, CritGood J h := by
  have h1 : ∀ᵐ h ∂P, ∀ n, EdgeGood (par n) J h :=
    ae_all_iff.2 fun n => S03A9A.edge_good (par_mem n) hJ hL
  filter_upwards [h1, (hu.1 U J hJ).2 P hP hL] with h h2 h3
  refine ⟨by_contra fun hn => ?_, h2⟩
  have h4 := h3.2 J hJ.1 hne subset_rfl
  have h5 : boundaryCritical U J h = 0 := by
    unfold boundaryCritical; exact dite_eq_right hn
  rw [h5] at h4; exact absurd h4 (lt_irrefl _)

/-- The inclusion of a smaller window with a smaller edge. -/
def inclusion {I J : Set ℝ} (hV : V ≤ U) (hI : FlatEdge V I) (hIJ : I ⊆ J) : Collar U V I J where
  map := id
  inv := id
  edge := id
  extension := univ
  extension_open := isOpen_univ
  extension_contains := subset_univ _
  analytic := fun _ _ => analyticAt_id
  injective := injOn_id _
  inverse := fun _ _ => rfl
  inverse_analytic := fun _ _ => analyticAt_id
  edge_chart := ⟨⟨differentiableOn_id, injOn_id _, fun _ hz => hV hz⟩, hI, fun x hx =>
    ⟨hIJ hx, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩
  edge_values := fun _ _ => rfl
  edge_derivative := fun _ _ => by simp

theorem Vg_of (J : Set ℝ) (h : Fld U) (μ : Measure ℝ) (H : BoundarySequenceLimit J par h μ) :
    Vg J (fun n => boundaryBelow (par n) J h) μ := H

/-- **Two good fields which agree in a chart have the same critical length there.** -/
theorem crit_cov {U₁ U₂ : Window} {I J₁ J₂ : Set ℝ} (hJ₁ : FlatEdge U₁ J₁) (hJ₂ : FlatEdge U₂ J₂)
    {h₁ : Fld U₁} {h₂ : Fld U₂} (H₁ : CritGood J₁ h₁) (H₂ : CritGood J₂ h₂)
    (c₁ : Collar U₁ V I J₁) (c₂ : Collar U₂ V I J₂)
    (e : chargedField (V := V) 2 c₁.map (fun _ => 0) h₁ =
      chargedField (V := V) 2 c₂.map (fun _ => 0) h₂)
    {B : Set ℝ} (hB : MeasurableSet B) (hBI : B ⊆ I) :
    boundaryCritical U₁ J₁ h₁ (c₁.edge '' B) = boundaryCritical U₂ J₂ h₂ (c₂.edge '' B) := by
  have hI : IsOpen I := c₁.edge_chart.2.1.1
  have hL : ∀ {W : Window} {J : Set ℝ} (c : Collar W V I J),
      ContinuousOn (fun x : ℝ => Real.log ‖deriv c.map (x:ℂ)‖ / 2) I := fun c =>
    ((collar_log_cont c).comp Complex.continuous_ofReal.continuousOn
      fun x hx => Or.inr (mem_image_of_mem _ hx)).div_const 2
  have hfin : ∀ {W : Window} {T : Set ℝ} (h : Fld W) (n : ℕ), ∀ C, IsCompact C → C ⊆ T →
      boundaryBelow (par n) T h C < ⊤ := fun h n C hC hCT =>
    (P88.below_fin (par_mem n).2 _ h).2 C hC hCT
  have i₁ := collar_edge_inj hJ₁ c₁
  have i₂ := collar_edge_inj hJ₂ c₂
  have s₁ := Vg_of _ _ _ H₁.spec
  have s₂ := Vg_of _ _ _ H₂.spec
  have v₁ : Vg I (fun n => boundaryBelow (par n) I (chargedField (V := V) 2 c₁.map (fun _ => 0) h₁))
      (pull I c₁.edge (fun y : ℝ => (c₁.inv (y : ℂ)).re) (boundaryCritical U₁ J₁ h₁)) := by
    have h3 := vague_weight hI (fun n => pull_off hI _)
      (fun n C hC hCI => i₁.pull_finite (hfin h₁ n) hC hCI) (i₁.vg s₁) (residual_tendsto par_tendsto) (hL c₁)
    refine cast (congrArg (fun m => Vg I m _) (funext fun n => ?_)) h3
    exact (edge_step (par_mem n) hJ₁ (H₁.edge n) c₁).symm
  have key := i₂.limit (hfin h₂) s₂ v₁ (residual_tendsto par_tendsto) (hL c₂) fun n => by
    rw [e]; exact edge_step (par_mem n) hJ₂ (H₂.edge n) c₂
  have := congrArg (fun m : Measure ℝ => m B) key
  simpa only [i₁.pull_apply _ hB hBI, i₂.pull_apply _ hB hBI] using this

end CriticalFK.P223
