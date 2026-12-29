import CriticalFK.P652Redraw
import CriticalFK.P908Rim

/-! P652: the tree space with spare samples. For every disk and every number there is one spare sample `inr (y, u)` with this disk and
this target; the spare samples have measure zero. On the larger space every question (disk, target) has an answer. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P652
open S48

/-- The path which stays at `(u, 0)`. -/
def still (u : ℝ) : S05.LengthPath :=
  ⟨fun _ => (u, 0), IsCadlag.const⟩

def spare : S05.Component S05.D :=
  ⟨(((0 : S04.StripField), 0, 0), 0), id, 0, 0, fun _ _ => 0, 0⟩

def stillBranch (u : ℝ) : S07.Branch S05.D where
  parent := spare
  exploration := ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => none⟩, still u, 1, fun _ => none, fun _ => none⟩

lemma measurable_still : Measurable still :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun _ => measurable_id.prodMk measurable_const)

lemma side_still (u : ℝ) : S07.sidePath (S07.branchPath (stillBranch u)) .left 0 = u := rfl

/-- The path which stays has no jump. -/
lemma still_none (u : ℝ) (n : ℕ) : S07.jumpEnumeration (S07.branchPath (stillBranch u)) n = none := by
  by_contra h
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
  have hJ := (((P142.isJumpEnumeration.2 (S07.branchPath (stillBranch u))).1 j).2 ⟨n, hj⟩).2.2
  apply hJ
  have hc : S07.sidePath (S07.branchPath (stillBranch u)) j.2 = fun _ => S07.coordinate j.2 (u, 0) := rfl
  unfold S07.sideJump S07.sideLeft
  rw [hc]
  by_cases hb : (𝓝[<] j.1) = ⊥
  · rw [leftLim_eq_of_eq_bot _ hb]; exact sub_self _
  · have : (𝓝[<] j.1).NeBot := ⟨hb⟩
    rw [leftLim_eq_of_tendsto tendsto_const_nhds]; exact sub_self _

variable {Ω : Type} [MeasurableSpace Ω]

/-- The tree space with spare samples. -/
def more (T : TreeSpace Ω) : TreeSpace (Ω ⊕ (LoopDisk × ℝ)) where
  law := T.law.map Sum.inl
  disk := Sum.elim T.disk Prod.fst
  branch := Sum.elim T.branch fun q => stillBranch q.2
  shut := Sum.elim T.shut fun _ _ => 0
  shift n := Sum.elim (fun ω => Sum.inl (T.shift n ω)) Sum.inr

variable {T : TreeSpace Ω}

lemma embed_inl : MeasurableEmbedding (Sum.inl : Ω → Ω ⊕ (LoopDisk × ℝ)) :=
  ⟨Sum.inl_injective, measurable_inl, fun {_} hs => measurableSet_inl_image.2 hs⟩

lemma ask_inl (ω : Ω) : ask (more T) (Sum.inl ω) = ask T ω := rfl
lemma ask_inr (q : LoopDisk × ℝ) : ask (more T) (Sum.inr q) = q := rfl

lemma more_tree (hT : IsDiskTree T) : IsDiskTree (more T) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hT
  have mp : Measurable (more T).path := by
    refine Measurable.sumElim h3 ?_
    exact measurable_const.prodMk (measurable_still.comp measurable_snd)
  have ms : ∀ n, Measurable ((more T).shift n) := fun n => Measurable.sumElim (measurable_inl.comp (h4 n)) measurable_inr
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).2 h1, Measurable.sumElim h2 measurable_fst, mp, ms, ?_, ?_, ?_, ?_⟩
  · intro n z
    exact Measurable.sumElim (h5 n z) measurable_const
  · change (T.law.map Sum.inl).map (Sum.elim T.disk Prod.fst) = _
    rw [Measure.map_map (Measurable.sumElim h2 measurable_fst) measurable_inl]
    exact h6
  · have m1 : Measurable fun ω => ((more T).path ω, fun n => (more T).shift n ω) := mp.prodMk (Measurable.of_eval ms)
    have m2 : Measurable fun ω => (T.path ω, fun n => T.shift n ω) := h3.prodMk (Measurable.of_eval h4)
    have m3 : Measurable fun f : ℕ → Ω => fun n => (Sum.inl (f n) : Ω ⊕ (LoopDisk × ℝ)) :=
      Measurable.of_eval fun n => measurable_inl.comp (measurable_pi_apply n)
    have pp : IsProbabilityMeasure ((S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => T.law)) := by
      rw [← h7]; exact (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 h1
    have ps : IsProbabilityMeasure (S07.uniformSplitLaw 1) := P488.split_prob ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    change (T.law.map Sum.inl).map _ = _
    rw [Measure.map_map m1 measurable_inl]
    have e1 : (fun ω => ((more T).path ω, fun n => (more T).shift n ω)) ∘ Sum.inl =
        Prod.map id (fun f : ℕ → Ω => fun n => (Sum.inl (f n) : Ω ⊕ (LoopDisk × ℝ))) ∘ fun ω => (T.path ω, fun n => T.shift n ω) := rfl
    rw [e1, ← Measure.map_map (measurable_id.prodMap m3) m2, h7, ← Measure.map_prod_map _ _ measurable_id m3, Measure.map_id]
    congr 1
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => T.law) (f := fun _ => Sum.inl) fun _ => measurable_inl
  · exact (embed_inl.ae_map_iff).2 h8

lemma more_ask (hT : IsDiskTree T) : (more T).law.map (ask (more T)) = T.law.map (ask T) := by
  change (T.law.map Sum.inl).map _ = _
  rw [Measure.map_map (measurable_ask (more_tree hT)) measurable_inl]
  rfl

lemma more_free (hT : IsDiskTree T) (hf : TargetFree T) : TargetFree (more T) := (more_ask hT).trans hf

/-- The good samples: paths without negative heights and with different jumps. -/
theorem exists_good (hT : IsDiskTree T) : ∃ G : Set Ω, MeasurableSet G ∧ T.law Gᶜ = 0 ∧
    ∀ ω ∈ G, (∀ a t, 0 ≤ S07.sidePath (T.path ω) a t) ∧ T.path ω ∈ P660.RankSet := by
  have h1 := P660.rankSet_ae
  rw [← (P488.path_law hT).map_eq] at h1
  have h2 : ∀ᵐ ω ∂T.law, (∀ a t, 0 ≤ S07.sidePath (T.path ω) a t) ∧ T.path ω ∈ P660.RankSet := by
    filter_upwards [P660.goodStep_ae hT, ae_of_ae_map hT.2.2.1.aemeasurable h1] with ω h3 h4 using ⟨h3.2.1.1, h4⟩
  obtain ⟨N, h3, h4, h5⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  exact ⟨Nᶜ, h4.compl, by rwa [compl_compl], fun ω hω => by_contra fun h => hω (h3 h)⟩

/-- **An answer to every question.** `f q s` has disk and target `q`, always; for almost every `q` it is drawn from the conditional law of `T`. -/
theorem exists_draw [StandardBorelSpace Ω] (hT : IsDiskTree T) :
    ∃ f : (LoopDisk × ℝ) → unitInterval → Ω ⊕ (LoopDisk × ℝ), Measurable (Function.uncurry f) ∧ (∀ q s, ask (more T) (f q s) = q) ∧
      (∀ q s, (∀ n, S07.jumpEnumeration ((more T).path (f q s)) n = none) ∨
        ((∀ a t, 0 ≤ S07.sidePath ((more T).path (f q s)) a t) ∧ (more T).path (f q s) ∈ P660.RankSet)) ∧
      ∃ κ : Kernel (LoopDisk × ℝ) (Ω ⊕ (LoopDisk × ℝ)), IsRedraw (more T) κ ∧ ∀ q, κ q = volume.map (f q) := by
  have := standard_loopDisk
  let := upgradeStandardBorel LoopDisk
  have hp : IsProbabilityMeasure T.law := hT.1
  obtain ⟨κ, hκ⟩ := exists_redraw hT
  obtain ⟨g, hg, hgκ⟩ := redraw_noise hT hκ
  obtain ⟨G, hG, hG0, hGood⟩ := exists_good hT
  have hk := measurable_ask hT
  have hmk : IsMarkovKernel κ := hκ.1
  let f : (LoopDisk × ℝ) → unitInterval → Ω ⊕ (LoopDisk × ℝ) := fun q s => if ask T (g q s) = q ∧ g q s ∈ G then Sum.inl (g q s) else Sum.inr q
  have hf : Measurable (Function.uncurry f) := by
    refine Measurable.ite ?_ (measurable_inl.comp hg) (measurable_inr.comp measurable_fst)
    exact (measurableSet_eq_fun (hk.comp hg) measurable_fst).inter (hg hG)
  have hfq : ∀ q, Measurable (f q) := fun q => hf.comp measurable_prodMk_left
  refine ⟨f, hf, fun q s => ?_, fun q s => ?_, ?_⟩
  · by_cases h : ask T (g q s) = q ∧ g q s ∈ G
    · have e : f q s = Sum.inl (g q s) := by simp only [f]; rw [ite_eq_left h]
      rw [e, ask_inl, h.1]
    · have e : f q s = Sum.inr q := by simp only [f]; rw [ite_eq_right h]
      rw [e, ask_inr]
  · by_cases h : ask T (g q s) = q ∧ g q s ∈ G
    · have e : f q s = Sum.inl (g q s) := by simp only [f]; rw [ite_eq_left h]
      rw [e]; exact Or.inr (hGood _ h.2)
    · have e : f q s = Sum.inr q := by simp only [f]; rw [ite_eq_right h]
      rw [e]; exact Or.inl fun n => still_none q.2 n
  · let κ' : Kernel (LoopDisk × ℝ) (Ω ⊕ (LoopDisk × ℝ)) := ⟨fun q => volume.map (f q), by
      refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
      have e : (fun q => (volume.map (f q)) B) = fun q => (volume : Measure unitInterval) (Prod.mk q ⁻¹' (Function.uncurry f ⁻¹' B)) :=
        funext fun q => Measure.map_apply (hfq q) hB
      rw [e]; exact measurable_measure_prodMk_left (hf hB)⟩
    have hκ' : ∀ q, κ' q = volume.map (f q) := fun _ => rfl
    refine ⟨κ', ⟨⟨fun q => ?_⟩, ?_⟩, hκ'⟩
    · rw [hκ']; exact (Measure.isProbabilityMeasure_map_iff (hfq q).aemeasurable).2 inferInstance
    · have hm' : IsMarkovKernel κ' := ⟨fun q => by rw [hκ']; exact (Measure.isProbabilityMeasure_map_iff (hfq q).aemeasurable).2 inferInstance⟩
      have pq : IsProbabilityMeasure (T.law.map (ask T)) := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 hp
      have h1 : κ.map Sum.inl =ᵐ[T.law.map (ask T)] κ' := by
        filter_upwards [redraw_fibre hT hκ, redraw_ae hT hκ (measure_eq_zero_iff_ae_notMem.1 hG0)] with q h2 h3
        have hgq : Measurable (g q) := hg.comp measurable_prodMk_left
        rw [Kernel.map_apply _ measurable_inl, hκ', ← hgκ q, Measure.map_map measurable_inl hgq]
        rw [← hgκ q] at h2 h3
        refine Measure.map_congr ?_
        filter_upwards [ae_of_ae_map hgq.aemeasurable h2, ae_of_ae_map hgq.aemeasurable h3] with s h4 h5
        have h6 : ask T (g q s) = q ∧ g q s ∈ G := ⟨h4, not_not.1 h5⟩
        simp only [f, Function.comp]; rw [ite_eq_left h6]
      rw [more_ask hT, ← Measure.compProd_congr h1]
      have m1 : Measurable fun ω => (ask T ω, ω) := hk.prodMk measurable_id
      have m2 : Measurable fun ω => (ask (more T) ω, ω) := (measurable_ask (more_tree hT)).prodMk measurable_id
      change (T.law.map Sum.inl).map _ = _
      rw [Measure.map_map m2 measurable_inl]
      have e : (fun ω => (ask (more T) ω, ω)) ∘ Sum.inl = Prod.map id Sum.inl ∘ fun ω => (ask T ω, ω) := rfl
      rw [e, ← Measure.map_map (measurable_id.prodMap measurable_inl) m1, hκ.2, Measure.compProd_map measurable_inl]

end CriticalFK.P652
#print axioms CriticalFK.P652.exists_draw
