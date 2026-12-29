import CriticalFK.P860Chord
import CriticalFK.P860Meas
import CriticalFK.P614Plan

/-!
# P860: the chord theorem on the tree of level lines, and `P614.Gap1`

The chart of a node does not depend on the line of the node, so the chord theorem holds with the random chart. A contact `x` is the
image of a boundary point which is neither `0` nor `∞`; near `x` the count for one of countably many discs applies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric IGBlueprint CriticalFK.P302 CriticalFK.P25
open scoped NNReal ENNReal

namespace CriticalFK.P860

/-! ### The random chart -/

theorem tl_self (κ : Nd) : ∀ ν : Nd, ν.length ≤ κ.length → Tr.tl {κ}ᶜ ν
  | [], _ => trivial
  | _ :: ν, h => ⟨tl_self κ ν (by rw [List.length_cons] at h; omega), fun e => by
      rw [List.length_cons, show ν = κ from e] at h; omega⟩

theorem fh_run {f : SphereMap} {c : Curve} (hc : halfChord c) (t : ℝ) : Fh f (c.run t) = f (c.run t) := by
  unfold Fh; exact ite_eq_left (hc.2.2 (Lib.N10_9Fin.run_mem _ _))

/-- **Resampling of the line of a node**: its chart does not depend on it. -/
theorem ae_resample {T : Tr} {B : ℝ} (hOk : T.Ok B) (κ : Nd) {Q : SphereMap → Curve → Prop}
    (hQ : Measurable fun p : Om × Curve => Q (T.ch κ p.1) p.2) (h : ∀ ω, ∀ᵐ c ∂(T.S κ).law, Q (T.ch κ ω) c) :
    ∀ᵐ ω ∂T.P, Q (T.ch κ ω) (ω κ) := by
  classical
  have hprob := fun ν => (hOk ν).prob
  have hdiag : Measurable fun ω : Om => ((ω, ω κ) : Om × Curve) := measurable_id.prodMk (measurable_pi_apply κ)
  have e := Lib.N6_4.infinitePi_eq_map_update (fun ν => (T.S ν).law) (fun ν => (T.S ν).law) κ (fun _ _ => rfl)
  have hum := Lib.N6_4.measurable_updateMap (X := Curve) κ
  have hset : MeasurableSet {ω : Om | Q (T.ch κ ω) (ω κ)} := measurableSet_setOfPred.2 (hQ.comp hdiag)
  show ∀ᵐ ω ∂Measure.infinitePi fun ν => (T.S ν).law, _
  rw [e]
  refine (ae_map_iff hum.aemeasurable hset).2 ?_
  have hsw : MeasurableSet {p : Curve × Om | Q (T.ch κ p.2) p.1} := measurableSet_setOfPred.2 (hQ.comp measurable_swap)
  have key : ∀ᵐ p ∂((T.S κ).law.prod (Measure.infinitePi fun ν => (T.S ν).law)), Q (T.ch κ p.2) p.1 :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hsw).2
      ((Measure.ae_ae_comm (p := fun (c : Curve) (ω : Om) => Q (T.ch κ ω) c) hsw).2 (Eventually.of_forall h))
  filter_upwards [key] with p hp
  have h1 : ∀ d : DecidableEq Nd, T.ch κ (@Function.update Nd (fun _ => Curve) d p.2 κ p.1) = T.ch κ p.2 := fun d => by
    convert (Tr.upd (T := T) (A := {κ}ᶜ) (μ := κ) (fun h => h rfl) p.2 p.1 (tl_self κ κ le_rfl)).1
  have h2 : ∀ d : DecidableEq Nd, @Function.update Nd (fun _ => Curve) d p.2 κ p.1 κ = p.1 := fun d =>
    @Function.update_self Nd (fun _ => Curve) d κ p.1 p.2
  exact (congrArg₂ Q (h1 _) (h2 _)).mpr hp

/-- The property of the chart and the line. -/
def Nq (X : ℂ) (R₀ : ℝ) (k : ℕ) (f : SphereMap) (c : Curve) : Prop := Far f X R₀ k → TCq (fun q => Fh f (c.run q)) X R₀

theorem measurable_Nq {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] {F : Ω → SphereMap} (hg : ∀ ω, Gd (F ω))
    (hm : ∀ z ∈ IGBlueprint.H, Measurable fun ω => F ω (IGBlueprint.pt z)) {π : α → Ω} (hπ : Measurable π) {C : α → Curve} (hC : Measurable C)
    (X : ℂ) (R₀ : ℝ) (k : ℕ) : Measurable fun a => Nq X R₀ k (F (π a)) (C a) := by
  have hF := measurable_Fh hg hm
  have hv : Measurable value := Lib.N34_4.OfChordMeas.measurable_value
  unfold Nq
  refine Measurable.imp ?_ ?_
  · unfold Far
    refine Measurable.forall fun n => ?_
    by_cases hn : TopologicalSpace.denseSeq ℂ n ∈ IGBlueprint.H
    · have h1 : Measurable fun a => localCoord (F (π a)) (TopologicalSpace.denseSeq ℂ n) := hv.comp ((hm _ hn).comp hπ)
      exact Measurable.imp measurable_const (Measurable.imp (measurableSet_setOfPred.1 (measurableSet_le (h1.dist measurable_const) measurable_const))
        measurable_const)
    · simp only [hn, false_imp_iff]; exact measurable_const
  · exact measurable_tcq (F := fun q a => Fh (F (π a)) ((C a).run q)) (fun q => hF.comp
      (hπ.prodMk ((Lib.N10_9Fin.measurable_run (q : ℝ)).comp hC))) X R₀

theorem nq_of {f : SphereMap} {X : ℂ} {R₀ : ℝ} {k : ℕ} (c : Curve) (hc : halfChord c) (h : TCq (fun q => f (c.run q)) X R₀) :
    Nq X R₀ k f c := fun _ => by
  have : (fun q : ℚ => Fh f (c.run q)) = fun q : ℚ => f (c.run q) := funext fun q => fh_run hc q
  rw [this]; exact h

/-- The chord theorem for one chart, in the form with `Nq`. -/
theorem ae_Nq {f : SphereMap} (hf : Gd f) {l r : ℝ} (hl : l = 0 ∨ l = -1) (hr : r = 0 ∨ r = -1) (X : ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀) (k : ℕ) :
    ∀ᵐ c ∂chordal 4 (Word.adjacent l r), Nq X R₀ k f c := by
  by_cases hfar : Far f X R₀ k
  · exact ae_tcq hf hl hr hR₀ hfar (F' := Nq X R₀ k f) (measurable_Nq (F := fun _ : Unit => f) (fun _ => hf) (fun _ _ => measurable_const)
      (π := fun _ => ()) measurable_const measurable_id X R₀ k) nq_of
  · exact Eventually.of_forall fun c h => absurd h hfar

theorem ae_node {κ : Nd} (hκ : κ ∈ Typed.Nf p4 (ty0 p4)) (X : ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀) (k : ℕ) :
    ∀ᵐ ω ∂(T0 p4).P, Nq X R₀ k ((T0 p4).ch κ ω) (ω κ) := by
  have hOk := T0_ok p4
  refine ae_resample hOk κ (measurable_Nq (fun ω => hOk.gd κ ω) (fun z hz => hOk.mch κ z hz) measurable_fst measurable_snd X R₀ k) fun ω => ?_
  obtain ⟨l, r, hl, hr, hlaw⟩ := law_node hκ
  rw [hlaw]
  exact ae_Nq (hOk.gd κ ω) hl hr X hR₀ k

/-- The line of a node is simple. -/
theorem ae_simple {κ : Nd} (hκ : κ ∈ Typed.Nf p4 (ty0 p4)) : ∀ᵐ ω ∂(T0 p4).P, (ω κ).Simple ∧ halfChord (ω κ) := by
  have hOk := T0_ok p4
  have hprob := fun ν => (hOk ν).prob
  obtain ⟨l, r, hl, hr, hlaw⟩ := law_node hκ
  have h1 := Lib.N7_4.ae_simple_halfChord_legal (k := 4) ⟨by norm_num, le_rfl⟩ (w := Word.adjacent l r)
    (Lib.N7_1.legal_adj (by rcases hl with h | h <;> rw [h] <;> norm_num) (by rcases hr with h | h <;> rw [h] <;> norm_num))
  rw [← hlaw, ← (measurePreserving_eval_infinitePi (fun ν => ((T0 p4).S ν).law) κ).map_eq] at h1
  exact ae_of_ae_map (measurable_pi_apply κ).aemeasurable h1

/-! ### The contacts -/

theorem count_contact {f : SphereMap} (hf : Gd f) {c : Curve} (hs : c.Simple) (hc : halfChord c)
    (h : ∀ (i j k : ℕ), Far f (TopologicalSpace.denseSeq ℂ i) (1 / ((j : ℝ) + 1)) k →
      TCq (fun q => Fh f (c.run q)) (TopologicalSpace.denseSeq ℂ i) (1 / ((j : ℝ) + 1)))
    {x : ℂ} (hx : x ∈ IGBlueprint.H) {s : Sph} (hst : s ∈ c.trace) (hsx : f s = IGBlueprint.pt x) (h0 : s ≠ IGBlueprint.pt 0) (hp : s ≠ pole) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ IGBlueprint.H ∧ Count U (IGBlueprint.pt ⁻¹' (f '' c.trace)) := by
  have hscl : s ∈ closure half := hc.2.2 hst
  obtain ⟨w₀, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  have hw0 : 0 < ‖w₀‖ := norm_pos_iff.2 fun e => h0 (by rw [e]; rfl)
  -- a compact set which does not contain the source point
  set A : Set Sph := IGBlueprint.pt '' {w | ‖w₀‖ / 2 < ‖w‖ ∧ ‖w‖ < 2 * ‖w₀‖} with hA
  have hAo : IsOpen A := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hKc : IsCompact (closure half \ A) := (isClosed_closure.isCompact).diff hAo
  have hfK : IsClosed (f '' (closure half \ A)) := (hKc.image_of_continuousOn (hf.cont.mono diff_subset)).isClosed
  have hxK : IGBlueprint.pt x ∉ f '' (closure half \ A) := by
    rintro ⟨y, hy, hy'⟩
    have := hf.inj hy.1 hscl (hy'.trans hsx.symm)
    exact hy.2 (by rw [this]; exact ⟨w₀, ⟨by linarith, by linarith⟩, rfl⟩)
  obtain ⟨R₁, hR₁, hball⟩ := Metric.isOpen_iff.1 (hfK.isOpen_compl.preimage (OnePoint.continuous_coe (X := ℂ))) x hxK
  have hann : ∀ w ∈ IGBlueprint.H, dist (localCoord f w) x < R₁ → ‖w₀‖ / 2 < ‖w‖ ∧ ‖w‖ < 2 * ‖w₀‖ := by
    intro w hw hd
    by_contra hne
    refine hball (mem_ball.2 hd) ⟨IGBlueprint.pt w, ⟨subset_closure ⟨w, hw, rfl⟩, ?_⟩, (hf.coe hw).2⟩
    rintro ⟨v, hv, hv'⟩
    obtain rfl : v = w := OnePoint.coe_injective hv'
    exact hne hv
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < R₁ / 5 by positivity)
  set R₀ : ℝ := 1 / ((j : ℝ) + 1) with hR₀
  have hR0 : 0 < R₀ := by positivity
  obtain ⟨_, hX, i, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty (ball x (R₀ / 2)) isOpen_ball ⟨x, mem_ball_self (by positivity)⟩
  set X := TopologicalSpace.denseSeq ℂ i with hXd
  have hXx : dist X x < R₀ / 2 := hX
  obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (show 0 < ‖w₀‖ / 2 by positivity)
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt (2 * ‖w₀‖)
  have hfar : Far f X R₀ (max k₁ k₂) := by
    intro n hn hd
    have h1 := dist_triangle (localCoord f (TopologicalSpace.denseSeq ℂ n)) X x
    obtain ⟨h2, h3⟩ := hann _ hn (by linarith)
    have a1 : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left _ _
    have a2 : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_right _ _
    refine ⟨((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hk₁.le).trans h2.le, by linarith⟩
  have ht := h i j _ hfar
  have e : (fun q : ℚ => Fh f (c.run q)) = fun q : ℚ => f (c.run q) := funext fun q => fh_run hc q
  rw [e] at ht
  have hcl : ∀ t, c.run t ∈ closure half := fun t => hc.2.2 (Lib.N10_9Fin.run_mem _ _)
  obtain ⟨C, D₀, hD₀, hcnt⟩ := cnt_of_tcq (γ := fun t => f (c.run t))
    (hf.cont.comp (Lib.N17_2Window.continuous_run c).continuousOn fun t _ => hcl t)
    (fun t ht t' ht' htt => hs ht ht' (hf.inj (hcl t) (hcl t') htt)) ht
  refine ⟨ball x (R₀ / 2) ∩ IGBlueprint.H, isOpen_ball.inter QuantumZipper.isOpen_H, ⟨mem_ball_self (by positivity), hx⟩, inter_subset_right,
    fun K hK _ => ⟨127 / 64, ⟨by norm_num, by norm_num⟩, C, D₀, hD₀, fun D hD 𝒜 h𝒜 hdis => hcnt D hD 𝒜 (fun a ha => ?_) hdis⟩⟩
  obtain ⟨h1, h2, h3⟩ := h𝒜 a ha
  refine ⟨h1, fun z hz => ⟨?_, ?_⟩, h3⟩
  · obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := (h2 hz).1
    exact ⟨t, ht, hy⟩
  · have h4 : dist z x < R₀ / 2 := (hK (h2 hz).2).1
    have h5 := dist_triangle z x X
    rw [dist_comm x X] at h5
    rw [mem_closedBall]; linarith

/-- **`P614.Gap1`**, no hypotheses. -/
theorem Gap1_of : CriticalFK.P614.Gap1 := by
  have hall : ∀ κ : Nd, ∀ᵐ ω ∂(T0 p4).P, κ ∈ Typed.Nf p4 (ty0 p4) → ((ω κ).Simple ∧ halfChord (ω κ)) ∧
      ∀ (i j k : ℕ), Far ((T0 p4).ch κ ω) (TopologicalSpace.denseSeq ℂ i) (1 / ((j : ℝ) + 1)) k →
        TCq (fun q => Fh ((T0 p4).ch κ ω) ((ω κ).run q)) (TopologicalSpace.denseSeq ℂ i) (1 / ((j : ℝ) + 1)) := by
    intro κ
    by_cases hκ : κ ∈ Typed.Nf p4 (ty0 p4)
    · filter_upwards [ae_simple hκ, ae_all_iff.2 fun i => ae_all_iff.2 fun j : ℕ => ae_all_iff.2 fun k =>
        ae_node hκ (TopologicalSpace.denseSeq ℂ i) (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity) k] with ω h1 h2 _
      exact ⟨h1, h2⟩
    · exact Eventually.of_forall fun ω h => absurd h hκ
  filter_upwards [ae_all_iff.2 hall] with ω hω κ hκ _
  obtain ⟨⟨hs, hc⟩, h⟩ := hω κ hκ
  have hf := (T0_ok p4).gd κ ω
  set f := (T0 p4).ch κ ω with hfd
  refine ⟨IGBlueprint.pt ⁻¹' {f (IGBlueprint.pt 0), f pole}, ((Set.toFinite _).preimage OnePoint.coe_injective.injOn).countable, fun x hx => ?_⟩
  obtain ⟨⟨hxH, s, hst, hsx⟩, hxe⟩ := hx
  refine count_contact hf hs hc h hxH hst.1 hsx (fun e => hxe ?_) fun e => hxe ?_
  · show IGBlueprint.pt x ∈ ({f (IGBlueprint.pt 0), f pole} : Set Sph)
    rw [← hsx, e]; exact Or.inl rfl
  · show IGBlueprint.pt x ∈ ({f (IGBlueprint.pt 0), f pole} : Set Sph)
    rw [← hsx, e]; exact Or.inr rfl

end CriticalFK.P860
