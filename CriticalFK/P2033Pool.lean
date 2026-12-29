import CriticalFK.P1550Plan
import CriticalFK.P1758Root

/-! P2033, part 2: exact chances of the loops in disjoint windows give pools for all windows at once. The seed of a window draws ONE loop of the window with
chances in proportion to the weights there; given that the central loop is a loop of the window, the seed is conditioned to draw it. So the list has one entry. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P2033
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1758 CriticalFK.S15
open CriticalFK.P1602 (RootView rootView)
open ST3 (Loop)

abbrev Both := PlaneField × S10.AuxiliaryField

/-- Density of the seed, if the hidden index is j. -/
def dens (w : ℕ → ℝ≥0∞) (j : ℕ) (u : ℝ) : ℝ≥0∞ := (if pick w u = j then 1 else 0) / (w j / ∑' k, w k)

variable {w : ℕ → ℝ≥0∞}

theorem tsum_ne {j : ℕ} (h : w j ≠ 0) : ∑' k, w k ≠ 0 := fun h0 => h (ENNReal.tsum_eq_zero.1 h0 j)

theorem dens_one (hf : ∑' k, w k ≠ ∞) {j : ℕ} (h : w j ≠ 0) : ∫⁻ u, dens w j u ∂seedLaw = 1 := by
  have h0 := tsum_ne h
  have h1 : w j / ∑' k, w k ≠ 0 := ENNReal.div_ne_zero.2 ⟨h, hf⟩
  have h2 : w j / ∑' k, w k ≠ ∞ := ENNReal.div_ne_top (ne_top_of_le_ne_top hf (ENNReal.le_tsum j)) h0
  unfold dens
  simp_rw [div_eq_mul_inv (a := ite _ _ _)]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h1), pick_int h0 hf, ENNReal.mul_inv_cancel h1 h2]

theorem dens_split (hf : ∑' k, w k ≠ ∞) {u : ℝ} (hu : u < 1) (z : ℝ≥0∞) : ∑' j, z * w j * dens w j u = ∑' j, z * w j := by
  by_cases h0 : ∑' k, w k = 0
  · have h := ENNReal.tsum_eq_zero.1 h0
    simp [h]
  have hp := pick_pos h0 hf hu
  have h2 : w (pick w u) ≠ ∞ := ne_top_of_le_ne_top hf (ENNReal.le_tsum _)
  rw [tsum_eq_single (pick w u), ENNReal.tsum_mul_left, mul_assoc]
  · congr 1
    rw [dens, ite_eq_left rfl, one_div, ENNReal.inv_div (.inl hf) (.inl h0), ENNReal.mul_div_cancel hp h2]
  · intro j hj
    rw [dens, ite_eq_right (Ne.symm hj)]; simp

theorem dens_measurable {X : Type*} [MeasurableSpace X] {w : X → ℕ → ℝ≥0∞} (hw : ∀ n, Measurable fun x => w x n) {u : X → ℝ} (hu : Measurable u) (j : ℕ) :
    Measurable fun x => dens (w x) j (u x) :=
  (term_measurable hw hu j).div ((hw j).div (Measurable.tsum hw))

section Family
variable {n : ℕ} (U : Fin n → Window) (f : ∀ i, LocalPair (U i) → ℕ → Loop) (w : ∀ i, LocalPair (U i) → ℕ → ℝ≥0∞)

/-- The central loop is the loop j of the list of the window i. -/
def Hit (u : RootView) (k : Fin n × ℕ) : Prop :=
  w k.1 (S16.localFields (U k.1) u.1) k.2 ≠ 0 ∧ u.2 = f k.1 (S16.localFields (U k.1) u.1) k.2

def seedDens (F : Both) (k : Fin n × ℕ) (v : Fin n → Seeds) : ℝ≥0∞ := dens (w k.1 (S16.localFields (U k.1) F)) k.2 (v k.1 key)

/-- The pools of all windows. -/
def pools : Kernel RootView (Fin n → Seeds) :=
  haveI := seeds_prob
  poolKernel (Measure.pi fun _ : Fin n => seedsLaw) (hiddenDensity Prod.fst (Hit U f w) (seedDens U w))

variable {U f w}

theorem hit_measurable' (hf : ∀ i j, Measurable fun l => f i l j) (hw : ∀ i j, Measurable fun l => w i l j) (k : Fin n × ℕ) :
    MeasurableSet {u | Hit U f w u k} := by
  have hn : Measurable fun u : RootView => S16.localFields (U k.1) u.1 := (P589.localFields_measurable _).comp measurable_fst
  exact ((hw k.1 k.2).comp hn (measurableSet_singleton 0)).compl.inter (measurableSet_eq_fun measurable_snd ((hf k.1 k.2).comp hn))

theorem seedDens_measurable (hw : ∀ i j, Measurable fun l => w i l j) (k : Fin n × ℕ) :
    Measurable fun p : Both × (Fin n → Seeds) => seedDens U w p.1 k p.2 :=
  dens_measurable (w := fun p : Both × (Fin n → Seeds) => w k.1 (S16.localFields (U k.1) p.1))
    (fun j => (hw k.1 j).comp ((P589.localFields_measurable _).comp measurable_fst))
    ((measurable_pi_apply key).comp ((measurable_pi_apply k.1).comp measurable_snd)) k.2

theorem coordinate (i : Fin n) : MeasurePreserving (fun v : Fin n → Seeds => v i key) (Measure.pi fun _ => seedsLaw) seedLaw := by
  have := seeds_prob
  exact key_preserving.comp (measurePreserving_eval (fun _ : Fin n => seedsLaw) i)

theorem seedDens_one (hfin : ∀ i l, ∑' j, w i l j ≠ ∞) (u : RootView) (k : Fin n × ℕ) (h : Hit U f w u k) :
    ∫⁻ v, seedDens U w u.1 k v ∂(Measure.pi fun _ => seedsLaw) = 1 := by
  rw [← dens_one (hfin _ _) h.1]
  exact (coordinate k.1).lintegral_comp (dens_measurable (w := fun _ : ℝ => w k.1 (S16.localFields (U k.1) u.1)) (fun _ => measurable_const) measurable_id k.2)

/-- **Pools from exact chances.** -/
theorem pools_right {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} [IsProbabilityMeasure (viewLaw x)]
    (hU : Pairwise fun i j => Disjoint (U i : Set ℂ) (U j : Set ℂ))
    (hf : ∀ i j, Measurable fun l => f i l j) (hw : ∀ i j, Measurable fun l => w i l j) (hfin : ∀ i l, ∑' j, w i l j ≠ ∞)
    {Z : Both → ℝ≥0∞} (hZ : Measurable Z)
    (hin : ∀ i, ∀ᵐ u ∂viewLaw x, ∀ j, w i (S16.localFields (U i) u.1) j ≠ 0 → (f i (S16.localFields (U i) u.1) j).trace ⊆ onSphere (U i))
    (honce : ∀ i, ∀ᵐ u ∂viewLaw x, ∀ j k, Hit U f w u (i,j) → Hit U f w u (i,k) → j = k)
    (hall : ∀ i, ∀ᵐ u ∂viewLaw x, u.2.trace ⊆ onSphere (U i) → ∃ j, Hit U f w u (i,j))
    (hc : ∀ i j (A : Set Both), MeasurableSet A → viewLaw x (Prod.fst ⁻¹' A ∩ {u | Hit U f w u (i,j)}) =
      ∫⁻ F in A, Z F * w i (S16.localFields (U i) F) j ∂(viewLaw x).map Prod.fst) : P1550.RootsAt x U (pools U f w) := by
  have := seeds_prob
  have hR := hit_measurable' (U := U) hf hw
  have hd := seedDens_measurable (U := U) hw
  have hD : Measurable (Function.uncurry (hiddenDensity Prod.fst (Hit U f w) (seedDens U w))) := hidden_measurable measurable_fst hR hd
  have hm : IsMarkovKernel (pools U f w) := pool_markov _ hD (hidden_int _ (seedDens_one hfin))
  have hu : ∀ᵐ u ∂viewLaw x, ∀ k l, Hit U f w u k → Hit U f w u l → k = l := by
    filter_upwards [ae_all_iff.2 hin, ae_all_iff.2 honce] with u h1 h2
    rintro ⟨i,j⟩ ⟨i',j'⟩ hk hl
    have e : i = i' := by
      by_contra hne
      obtain ⟨q, hq⟩ : u.2.trace.Nonempty := range_nonempty _
      obtain ⟨z, hz, e1⟩ := h1 i j hk.1 (hk.2 ▸ hq)
      obtain ⟨z', hz', e2⟩ := h1 i' j' hl.1 (hl.2 ▸ hq)
      have e3 : z = z' := OnePoint.coe_injective (e1.trans e2.symm)
      exact Set.disjoint_left.1 (hU hne) hz (e3 ▸ hz')
    subst e
    rw [h2 i j j' hk hl]
  refine ⟨hm, ?_, fun i => ⟨fun _ => 1, fun l _ => f i l.1 (pick (w i l.1) (l.2 key)), measurable_const, fun _ => ?_, ?_⟩⟩
  · rw [← viewLaw_fst]
    refine hidden_free (viewLaw x) (Measure.pi fun _ : Fin n => seedsLaw) measurable_fst hR hd (seedDens_one hfin) hu
      (w := fun F k => Z F * w k.1 (S16.localFields (U k.1) F) k.2) (fun k => hZ.mul ((hw k.1 k.2).comp (P589.localFields_measurable _)))
      (fun k A hA => hc k.1 k.2 A hA) ?_
    have h1 : ∀ᵐ v ∂(Measure.pi fun _ : Fin n => seedsLaw), ∀ i, v i key < 1 := ae_all_iff.2 fun i =>
      (coordinate i).quasiMeasurePreserving.ae (p := fun u : ℝ => u < 1) ((ae_restrict_mem measurableSet_Ico).mono fun u hu => hu.2)
    filter_upwards [h1] with v hv F
    rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    exact tsum_congr fun i => dens_split (w := w i (S16.localFields (U i) F)) (hfin i _) (hv i) (Z F)
  · have hp : Measurable fun l : LocalPair (U i) × Seeds => pick (w i l.1) (l.2 key) :=
      pick_measurable (fun j => (hw i j).comp measurable_fst) ((measurable_pi_apply key).comp measurable_snd)
    exact measurable_from_prod_countable_right (f := fun q : ℕ × LocalPair (U i) => f i q.2 q.1) (fun j => hf i j) |>.comp (hp.prodMk measurable_fst)
  · have hp : Measurable fun r : RootView × (Fin n → Seeds) => pick (w i (S16.localFields (U i) r.1.1)) (r.2 i key) :=
      pick_measurable (fun j => (hw i j).comp ((P589.localFields_measurable _).comp measurable_fst.fst))
        ((measurable_pi_apply key).comp ((measurable_pi_apply i).comp measurable_snd))
    have key' : ∀ᵐ r ∂(viewLaw x) ⊗ₘ pools U f w, ∀ j, Only (Hit U f w) r.1 (i,j) → pick (w i (S16.localFields (U i) r.1.1)) (r.2 i key) = j := by
      refine ae_all_iff.2 fun j => ?_
      have hS : MeasurableSet {r : RootView × (Fin n → Seeds) | Only (Hit U f w) r.1 (i,j) → pick (w i (S16.localFields (U i) r.1.1)) (r.2 i key) = j} :=
        (measurable_fst (only_measurable hR (i,j))).imp (hp (measurableSet_singleton j))
      refine (Measure.ae_compProd_iff hS).2 (ae_of_all _ fun u => ?_)
      by_cases ho : Only (Hit U f w) u (i,j)
      · rw [pools, pool_apply _ hD, hidden_one ho.1 ho.2]
        refine (ae_withDensity_iff ((hd (i,j)).comp measurable_prodMk_left)).2 (ae_of_all _ fun v h0 _ => ?_)
        by_contra hne
        refine h0 ?_
        change dens _ _ _ = 0
        rw [dens, ite_eq_right hne, ENNReal.zero_div]
      · exact ae_of_all _ fun _ hh => absurd hh ho
    filter_upwards [key', P599.ae_fst_compProd _ (pools U f w) (hu.and (hall i))] with r h1 h2 h3
    obtain ⟨j, hj⟩ := h2.2 h3
    refine ⟨0, one_pos, ?_⟩
    rw [h1 j ⟨hj, h2.1⟩]
    exact hj.2

end Family
end CriticalFK.P2033
#print axioms CriticalFK.P2033.pools_right
