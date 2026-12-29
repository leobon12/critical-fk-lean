import CriticalFK.P910Law

/-! P910: induction on the address: the disk stays independent of rim and numbers, with law `unitLaw`. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S48 S07

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The disk at `a` is independent of rim and numbers. -/
def Free (Φ : FanSpace T Z) (a : List ℕ) : Prop := ∀ (A : Set State) (F : Set LoopDisk), MeasurableSet A → MeasurableSet F →
  Φ.law {z | st Φ a z ∈ A ∧ T.disk (Φ.node z a) ∈ F} = Φ.law {z | st Φ a z ∈ A} * unitLaw F

theorem free_joint {Φ : FanSpace T Z} (h : IsFan Φ) {a : List ℕ} (ha : Free Φ a) :
    Φ.law.map (fun z => (st Φ a z, T.disk (Φ.node z a))) = (Φ.law.map (st Φ a)).prod unitLaw := by
  have := unit_prob h.1
  have := h.2.2.2.1
  have hs := st_aemeasurable h a
  have hd : AEMeasurable (fun z => T.disk (Φ.node z a)) Φ.law := (h.1.2.1.comp (h.2.2.2.2.1 a)).aemeasurable
  have : IsProbabilityMeasure (Φ.law.map (st Φ a)) := (Measure.isProbabilityMeasure_map_iff hs).2 inferInstance
  refine (Measure.prod_eq fun A F hA hF => ?_).symm
  rw [Measure.map_apply_of_aemeasurable (hs.prodMk hd) (hA.prod hF), Measure.map_apply_of_aemeasurable hs hA]
  exact ha A F hA hF

/-- The node is drawn by the redraw averaged over the disk. -/
theorem node_draw {Φ : FanSpace T Z} (h : IsFan Φ) {a : List ℕ} (ha : Free Φ a) : ∃ κ : Kernel (LoopDisk × ℝ) Ω, IsRedraw T κ ∧
    ∀ (A : Set State) (B : Set Ω), MeasurableSet A → MeasurableSet B →
      Φ.law {z | st Φ a z ∈ A ∧ Φ.node z a ∈ B} = ∫⁻ q in A, avg κ B (aimM q) ∂Φ.law.map (st Φ a) := by
  have := unit_prob h.1
  have := h.2.2.2.1
  have hs := st_aemeasurable h a
  have : IsProbabilityMeasure (Φ.law.map (st Φ a)) := (Measure.isProbabilityMeasure_map_iff hs).2 inferInstance
  obtain ⟨κ, hκ, hlaw⟩ := h.2.2.2.2.2.2.2.2.2
  refine ⟨κ, hκ, fun A B hA hB => ?_⟩
  obtain ⟨f, hf, he⟩ := rim_below h a
  let g : Below Ω a.length → State := fun p => (f p, p.2.2)
  have hg : Measurable g := hf.prodMk measurable_snd.snd
  have hgz : ∀ᵐ z ∂Φ.law, st Φ a z = g (below Φ a.length z) := by
    filter_upwards [he] with z hz using Prod.ext hz rfl
  have h1 := hlaw a.length {a} (g ⁻¹' A) (fun _ => B) (by simp) (hg hA) (fun _ => hB)
  simp only [Finset.prod_singleton, Finset.mem_singleton, forall_eq] at h1
  have h2 : Φ.law {z | st Φ a z ∈ A ∧ Φ.node z a ∈ B} =
      ∫⁻ z in below Φ a.length ⁻¹' (g ⁻¹' A), κ (ask T (Φ.node z a)) B ∂Φ.law := by
    refine (measure_congr ?_).trans h1
    filter_upwards [hgz] with z hz
    change (st Φ a z ∈ A ∧ Φ.node z a ∈ B) = (g (below Φ a.length z) ∈ A ∧ Φ.node z a ∈ B)
    rw [hz]
  have hgm : Measurable fun z => g (below Φ a.length z) := hg.comp (below_measurable h _)
  have hd : Measurable fun z => T.disk (Φ.node z a) := h.1.2.1.comp (h.2.2.2.2.1 a)
  have hφ : Measurable fun p : State × LoopDisk => κ (p.2, aimM p.1) B :=
    (κ.measurable_coe hB).comp (measurable_snd.prodMk (aimM_measurable.comp measurable_fst))
  have h3 : ∫⁻ z in below Φ a.length ⁻¹' (g ⁻¹' A), κ (ask T (Φ.node z a)) B ∂Φ.law =
      ∫⁻ z in (fun z => (g (below Φ a.length z), T.disk (Φ.node z a))) ⁻¹' (A ×ˢ univ),
        κ (T.disk (Φ.node z a), aimM (g (below Φ a.length z))) B ∂Φ.law := by
    have e : (fun z => (g (below Φ a.length z), T.disk (Φ.node z a))) ⁻¹' (A ×ˢ univ) = below Φ a.length ⁻¹' (g ⁻¹' A) := by
      ext z; simp
    rw [e]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hgz, aim_ae h a] with z h4 h5
    have h6 : ask T (Φ.node z a) = (T.disk (Φ.node z a), aimM (g (below Φ a.length z))) := by
      rw [← h4, ← h5]; rfl
    rw [h6]
  have h7 : Φ.law.map (fun z => (g (below Φ a.length z), T.disk (Φ.node z a))) = (Φ.law.map (st Φ a)).prod unitLaw := by
    rw [← free_joint h ha]
    refine Measure.map_congr ?_
    filter_upwards [hgz] with z hz
    rw [hz]
  rw [h2, h3, ← setLIntegral_map (hA.prod .univ) hφ (hgm.prodMk hd), h7, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hφ.aemeasurable]
  rfl

/-- State, path and one piece. -/
theorem piece_free {Φ : FanSpace T Z} (h : IsFan Φ) {a : List ℕ} (ha : Free Φ a) (n : ℕ) :
    Φ.law.map (fun z => ((st Φ a z, Φ.path z a), T.disk (T.shift n (Φ.node z a)))) =
      (Φ.law.map (fun z => (st Φ a z, Φ.path z a))).prod unitLaw := by
  have hT := h.1
  have := unit_prob hT
  have := h.2.2.2.1
  have hs := st_aemeasurable h a
  have hp : Measurable fun z => Φ.path z a := hT.2.2.1.comp (h.2.2.2.2.1 a)
  have hq : AEMeasurable (fun z => (st Φ a z, Φ.path z a)) Φ.law := hs.prodMk hp.aemeasurable
  have hy' : Measurable fun ω => T.disk (T.shift n ω) := hT.2.1.comp (hT.2.2.2.1 n)
  have hy : Measurable fun z => T.disk (T.shift n (Φ.node z a)) := hy'.comp (h.2.2.2.2.1 a)
  have : IsProbabilityMeasure (Φ.law.map (fun z => (st Φ a z, Φ.path z a))) := (Measure.isProbabilityMeasure_map_iff hq).2 inferInstance
  obtain ⟨κ, hκ, hdraw⟩ := node_draw h ha
  have h1 (F : Set LoopDisk) (hF : MeasurableSet F) :
      (Φ.law.restrict ((fun z => T.disk (T.shift n (Φ.node z a))) ⁻¹' F)).map (fun z => (st Φ a z, Φ.path z a)) =
        unitLaw F • Φ.law.map (fun z => (st Φ a z, Φ.path z a)) := by
    have : IsFiniteMeasure ((Φ.law.restrict ((fun z => T.disk (T.shift n (Φ.node z a))) ⁻¹' F)).map (fun z => (st Φ a z, Φ.path z a))) :=
      inferInstance
    refine Measure.ext_prod fun {A E} hA hE => ?_
    have hE' : MeasurableSet (T.path ⁻¹' E) := hT.2.2.1 hE
    rw [Measure.map_apply_of_aemeasurable hq.restrict (hA.prod hE), Measure.restrict_apply' (hy hF), Measure.smul_apply,
      Measure.map_apply_of_aemeasurable hq (hA.prod hE), smul_eq_mul]
    have e1 : (fun z => (st Φ a z, Φ.path z a)) ⁻¹' (A ×ˢ E) ∩ (fun z => T.disk (T.shift n (Φ.node z a))) ⁻¹' F =
        {z | st Φ a z ∈ A ∧ Φ.node z a ∈ T.path ⁻¹' E ∩ (fun ω => T.disk (T.shift n ω)) ⁻¹' F} := by
      ext z; exact and_assoc
    have e2 : (fun z => (st Φ a z, Φ.path z a)) ⁻¹' (A ×ˢ E) = {z | st Φ a z ∈ A ∧ Φ.node z a ∈ T.path ⁻¹' E} := rfl
    rw [e1, e2, hdraw A _ hA (hE'.inter (hy' hF)), hdraw A _ hA hE',
      ← lintegral_const_mul _ (show Measurable fun q => avg κ (T.path ⁻¹' E) (aimM q) from (avg_measurable hT hE').comp aimM_measurable)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [aimed h a (avg_split hT h.2.1 hκ n hE hF)] with q hq'
    rw [hq', mul_comm]
  refine (Measure.prod_eq fun Q F hQ hF => ?_).symm
  rw [Measure.map_apply_of_aemeasurable (hq.prodMk hy.aemeasurable) (hQ.prod hF)]
  have h2 := congrArg (fun μ => μ Q) (h1 F hF)
  beta_reduce at h2
  rw [Measure.map_apply_of_aemeasurable hq.restrict hQ, Measure.restrict_apply' (hy hF), Measure.smul_apply, smul_eq_mul, mul_comm] at h2
  exact h2

theorem split_count (μ : Measure Z) {S : Set Z} {R : Z → ℕ} (hS : NullMeasurableSet S μ) (hR : Measurable R) :
    μ S = ∑' n, μ (R ⁻¹' {n} ∩ S) := by
  have e : S = ⋃ n, R ⁻¹' {n} ∩ S := by ext z; simp
  conv_lhs => rw [e]
  refine measure_iUnion₀ (fun n m hnm => (Disjoint.aedisjoint ?_)) fun n => (hR (measurableSet_singleton n)).nullMeasurableSet.inter hS
  rw [disjoint_left]
  rintro z ⟨h1, -⟩ ⟨h2, -⟩
  exact hnm (h1.symm.trans h2)

/-- The state of the child `b`, from state and path of the parent. -/
def nextState (b : List ℕ) (i : ℕ) (q : State × CornerPath) : State := (P912.childM b (P912.rankM q.2 i) q.1.1 q.2, q.1.2)
/-- The disk of the child, from the piece. -/
def nextDisk (b : List ℕ) (i : ℕ) (p : (State × CornerPath) × LoopDisk) : LoopDisk :=
  if (nextState b i p.1).1.1 = b then turn (p.1.1.2 b 0) p.2 else p.2

theorem nextState_measurable (b : List ℕ) (i : ℕ) : Measurable (nextState b i) :=
  ((childM_measurable b i).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

theorem nextDisk_measurable (b : List ℕ) (i : ℕ) : Measurable (nextDisk b i) := by
  have hm : Measurable fun p : (State × CornerPath) × LoopDisk => p.1.1.2 b 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply b).comp measurable_fst.fst.snd)
  exact Measurable.ite (((nextState_measurable b i).comp measurable_fst).fst.fst (measurableSet_singleton b))
    (P660.measurable_turn2.comp (hm.prodMk measurable_snd)) measurable_snd

theorem nextDisk_law (b : List ℕ) (i : ℕ) (q : State × CornerPath) {F : Set LoopDisk} (hF : MeasurableSet F) :
    unitLaw {y | nextDisk b i (q, y) ∈ F} = unitLaw F := by
  unfold nextDisk
  by_cases h : (nextState b i q).1.1 = b
  · simp only [h, ite_true]
    conv_rhs => rw [← P651.turn_law (q.1.2 b 0), Measure.map_apply (P651.measurable_turn _) hF]
    rfl
  · simp only [h, ite_false]; rfl

theorem free_step {Φ : FanSpace T Z} (h : IsFan Φ) {a : List ℕ} (ha : Free Φ a) (i : ℕ) : Free Φ (a ++ [i]) := by
  intro A F hA hF
  have hT := h.1
  have := unit_prob hT
  have := h.2.2.2.1
  set b := a ++ [i]
  let q : Z → State × CornerPath := fun z => (st Φ a z, Φ.path z a)
  let R : Z → ℕ := fun z => P912.rankM (Φ.path z a) i
  let y : ℕ → Z → LoopDisk := fun n z => T.disk (T.shift n (Φ.node z a))
  have hp : Measurable fun z => Φ.path z a := hT.2.2.1.comp (h.2.2.2.2.1 a)
  have hR : Measurable R := (P912.measurable_rankM i).comp hp
  have hq : AEMeasurable q Φ.law := (st_aemeasurable h a).prodMk hp.aemeasurable
  have hy (n) : Measurable (y n) := (hT.2.1.comp (hT.2.2.2.1 n)).comp (h.2.2.2.2.1 a)
  have : IsProbabilityMeasure (Φ.law.map q) := (Measure.isProbabilityMeasure_map_iff hq).2 inferInstance
  have hst : ∀ᵐ z ∂Φ.law, st Φ b z = nextState b i (q z) ∧ T.disk (Φ.node z b) = nextDisk b i (q z, y (R z) z) := by
    filter_upwards [P912.paths_ae h, h.2.2.2.2.2.2.2.1] with z h1 h2
    have e1 : st Φ b z = nextState b i (q z) := by
      refine Prod.ext ?_ rfl
      change P912.toCoord (Φ.rim z (a ++ [i])) = _
      rw [P660.rim_snoc, P912.child_eq (h1 a).1 (h1 a).2]
      rfl
    refine ⟨e1, ?_⟩
    have e2 : Φ.Fresh z b ↔ (nextState b i (q z)).1.1 = b := by
      rw [← e1]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' (by simp [b])⟩⟩
    rw [show T.disk (Φ.node z b) = Φ.given z a i from h2 a i]
    unfold FanSpace.given nextDisk
    rw [P912.bySize_eq (h1 a).2]
    dsimp only
    by_cases hf : Φ.Fresh z b
    · rw [ite_eq_left hf, ite_eq_left (e2.1 hf)]; rfl
    · rw [ite_eq_right hf, ite_eq_right fun h => hf (e2.2 h)]
  let S : Set Z := {z | nextState b i (q z) ∈ A}
  have hS : NullMeasurableSet S Φ.law := hq.nullMeasurable ((nextState_measurable b i) hA)
  let S' : Set Z := {z | nextState b i (q z) ∈ A ∧ nextDisk b i (q z, y (R z) z) ∈ F}
  have hpiece (n) : Φ.law (R ⁻¹' {n} ∩ {z | nextState b i (q z) ∈ A ∧ nextDisk b i (q z, y n z) ∈ F}) =
      Φ.law (R ⁻¹' {n} ∩ S) * unitLaw F := by
    let Q : Set (State × CornerPath) := {p | P912.rankM p.2 i = n ∧ nextState b i p ∈ A}
    have hQ : MeasurableSet Q := (((P912.measurable_rankM i).comp measurable_snd) (measurableSet_singleton n)).inter
      ((nextState_measurable b i) hA)
    have hV : MeasurableSet ({p | p.1 ∈ Q ∧ nextDisk b i p ∈ F} : Set ((State × CornerPath) × LoopDisk)) :=
      (measurable_fst hQ).inter ((nextDisk_measurable b i) hF)
    have h1 := congrArg (fun μ => μ {p : (State × CornerPath) × LoopDisk | p.1 ∈ Q ∧ nextDisk b i p ∈ F}) (piece_free h ha n)
    beta_reduce at h1
    rw [Measure.map_apply_of_aemeasurable (hq.prodMk (hy n).aemeasurable) hV, Measure.prod_apply hV] at h1
    have e1 : (fun z => (q z, y n z)) ⁻¹' {p : (State × CornerPath) × LoopDisk | p.1 ∈ Q ∧ nextDisk b i p ∈ F} =
        R ⁻¹' {n} ∩ {z | nextState b i (q z) ∈ A ∧ nextDisk b i (q z, y n z) ∈ F} := by
      ext z; exact and_assoc
    have e2 : ∀ p : State × CornerPath, unitLaw (Prod.mk p ⁻¹' {p : (State × CornerPath) × LoopDisk | p.1 ∈ Q ∧ nextDisk b i p ∈ F}) =
        Q.indicator (fun _ => unitLaw F) p := by
      intro p
      by_cases hp' : p ∈ Q
      · rw [indicator_of_mem hp', ← nextDisk_law b i p hF]
        congr 1; ext x; simp [hp']
      · rw [indicator_of_notMem hp']
        exact measure_mono_null (t := ∅) (fun x hx => hp' hx.1) measure_empty
    rw [← e1]
    refine h1.trans ?_
    rw [lintegral_congr e2, lintegral_indicator hQ, setLIntegral_const, Measure.map_apply_of_aemeasurable hq hQ, mul_comm]
    rfl
  have hS' : NullMeasurableSet S' Φ.law := by
    have hy' : Measurable fun z => y (R z) z := P912.measurable_varying (f := fun z n => y n z) hy hR
    exact hS.inter ((hq.prodMk hy'.aemeasurable).nullMeasurable ((nextDisk_measurable b i) hF))
  have e1 : Φ.law {z | st Φ b z ∈ A ∧ T.disk (Φ.node z b) ∈ F} = Φ.law S' := by
    refine measure_congr ?_
    filter_upwards [hst] with z hz
    change (st Φ b z ∈ A ∧ T.disk (Φ.node z b) ∈ F) = (_ ∈ A ∧ _ ∈ F)
    rw [hz.1, hz.2]
  have e2 : Φ.law {z | st Φ b z ∈ A} = Φ.law S := by
    refine measure_congr ?_
    filter_upwards [hst] with z hz
    change (st Φ b z ∈ A) = (_ ∈ A)
    rw [hz.1]
  rw [e1, e2, split_count Φ.law hS' hR, split_count Φ.law hS hR, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [← hpiece n]
  congr 1
  ext z
  refine and_congr_right fun hn => ?_
  have hn' : R z = n := hn
  change (_ ∧ nextDisk b i (q z, y (R z) z) ∈ F) ↔ _
  rw [hn']
  rfl

theorem free_nil {Φ : FanSpace T Z} (h : IsFan Φ) : Free Φ [] := by
  intro A F hA hF
  have := unit_prob h.1
  have := h.2.2.2.1
  let c := P912.toCoord (startRim Φ.start)
  have hA' : MeasurableSet (Prod.mk c ⁻¹' A : Set P660.Marks) := measurable_prodMk_left hA
  have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h.1.2.1.comp (h.2.2.2.2.1 [])).prodMk h.2.2.2.2.2.1
  have key (F' : Set LoopDisk) (hF' : MeasurableSet F') : Φ.law {z | st Φ [] z ∈ A ∧ T.disk (Φ.node z []) ∈ F'} =
      unitLaw F' * P660.marksLaw (Prod.mk c ⁻¹' A) := by
    have h1 := congrArg (fun μ => μ (F' ×ˢ (Prod.mk c ⁻¹' A : Set P660.Marks))) h.2.2.2.2.2.2.1
    beta_reduce at h1
    rw [Measure.map_apply hm (hF'.prod hA'), Measure.prod_prod] at h1
    refine Eq.trans ?_ h1
    congr 1
    ext z
    exact and_comm
  have h1 := key univ .univ
  simp only [mem_univ, and_true, measure_univ, one_mul] at h1
  rw [key F hF, h1, mul_comm]

theorem free_all {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : Free Φ a := by
  induction a using List.reverseRecOn with
  | nil => exact free_nil h
  | append_singleton a i ih => exact free_step h ih i

/-- **The disk at every node of the limit fan has exactly the law `unitLaw`.** -/
theorem DiskLaw_of : DiskLaw := by
  intro Ω Z _ _ _ _ T Φ h a
  have := h.2.2.2.1
  ext F hF
  have hm : Measurable fun z => T.disk (Φ.node z a) := h.1.2.1.comp (h.2.2.2.2.1 a)
  rw [Measure.map_apply hm hF]
  have h1 := free_all h a univ F .univ hF
  simp only [mem_univ, true_and, ofPred_true, measure_univ, one_mul] at h1
  exact h1

#print axioms DiskLaw_of
end CriticalFK.P910
