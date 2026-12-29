import CriticalFK.P475Joint
import CriticalFK.P157Marks

/-! P475, part 13: **one step along the tree, with all later fractions.** The input is a rooted disk with the law `μ`, an independent free
field with constant `b` and independent uniform fractions at all nodes. On an event `K` on which the child number `n` exists with the constant
`b'`, the triple (disk of the child, field of the child, fractions below the label `k`) is again such an input. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked Node freshTreeUniforms RecursiveInput)
open S44 (levelLaw critLaw signedSample)

/-! ## The fractions -/

/-- The fractions below the label `k`. -/
def tl (k : ℕ) (U : Node → ℝ) : Node → ℝ := fun v => U (k :: v)

theorem measurable_tl (k : ℕ) : Measurable (tl k) := measurable_pi_iff.2 fun v => measurable_pi_apply (k :: v)

instance tree_prob : IsProbabilityMeasure freshTreeUniforms := P157.tree_prob

theorem split_tree (k : ℕ) : freshTreeUniforms.map (fun U => (U [], tl k U)) = un.prod freshTreeUniforms := by
  let e : Option Node → Node := fun o => o.elim [] fun v => k :: v
  have he : Function.Injective e := by
    rintro (_ | v) (_ | v') h
    · rfl
    · exact absurd h (by simp [e])
    · exact absurd h (by simp [e])
    · simpa [e] using h
  let g : ℝ × (Node → ℝ) → (Option Node → ℝ) := fun p o => o.elim p.1 p.2
  let r : (Option Node → ℝ) → ℝ × (Node → ℝ) := fun f => (f none, fun v => f (some v))
  have mg : Measurable g := measurable_pi_iff.2 fun o => by
    cases o with
    | none => exact measurable_fst
    | some v => exact (measurable_pi_apply v).comp measurable_snd
  have mr : Measurable r := (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun v => measurable_pi_apply _)
  have me : Measurable fun U : Node → ℝ => fun o => U (e o) := measurable_pi_iff.2 fun o => measurable_pi_apply _
  have a1 : freshTreeUniforms.map (fun U => fun o => U (e o)) = Measure.infinitePi fun _ : Option Node => un := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply me (MeasurableSet.pi s.countable_toSet fun o _ => ht o)]
    let t' : Node → Set ℝ := fun v => match v with
      | [] => t none
      | _ :: v' => t (some v')
    have ht' : ∀ o, t' (e o) = t o := fun o => by cases o <;> rfl
    have e1 : (fun U : Node → ℝ => fun o => U (e o)) ⁻¹' (Set.pi (s : Set (Option Node)) t) =
        Set.pi ((s.image e : Finset Node) : Set Node) t' := by
      ext U
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro h _ ⟨o, ho, rfl⟩
        rw [ht']; exact h o ho
      · intro h o ho
        have := h _ ⟨o, ho, rfl⟩
        rwa [ht'] at this
    rw [e1]
    unfold freshTreeUniforms
    rw [Measure.infinitePi_pi _ (by
      intro v hv
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hv
      rw [ht']; exact ht o), Finset.prod_image he.injOn]
    exact Finset.prod_congr rfl fun o _ => by rw [ht']
  have a2 : (un.prod freshTreeUniforms).map g = Measure.infinitePi fun _ : Option Node => un := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply mg (MeasurableSet.pi s.countable_toSet fun o _ => ht o)]
    have k1 : freshTreeUniforms (Set.pi ((Finset.eraseNone s : Finset Node) : Set Node) fun v => t (some v)) =
        ∏ v ∈ Finset.eraseNone s, un (t (some v)) := Measure.infinitePi_pi _ fun v _ => ht (some v)
    by_cases hn : none ∈ s
    · have e1 : g ⁻¹' (Set.pi (s : Set (Option Node)) t) = t none ×ˢ Set.pi ((Finset.eraseNone s : Finset Node) : Set Node) fun v => t (some v) := by
        ext p
        simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_eraseNone]
        exact ⟨fun h => ⟨h none hn, fun v hv => h (some v) hv⟩, fun h o ho => by cases o; exacts [h.1, h.2 _ ho]⟩
      have e2 : s = Finset.insertNone (Finset.eraseNone s) := by rw [Finset.insertNone_eraseNone, Finset.insert_eq_self.2 hn]
      rw [e1, Measure.prod_prod, k1]
      conv_rhs => rw [e2, Finset.prod_insertNone]
    · have e1 : g ⁻¹' (Set.pi (s : Set (Option Node)) t) = univ ×ˢ Set.pi ((Finset.eraseNone s : Finset Node) : Set Node) fun v => t (some v) := by
        ext p
        simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_eraseNone, mem_univ, true_and]
        exact ⟨fun h v hv => h (some v) hv, fun h o ho => by cases o; exacts [absurd ho hn, h _ ho]⟩
      have e2 : s = (Finset.eraseNone s).map Function.Embedding.some := by rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hn]
      rw [e1, Measure.prod_prod, k1, measure_univ, one_mul]
      conv_rhs => rw [e2, Finset.prod_map]
      rfl
  have a3 : (un.prod freshTreeUniforms) = ((un.prod freshTreeUniforms).map g).map r := by
    rw [Measure.map_map mr mg]
    exact (Measure.map_id).symm
  rw [a3, a2, ← a1, Measure.map_map mr me]
  rfl

/-! ## The coordinates -/

/-- The input of a tree: disk with the law `μ`, field with the constant `b`, fractions. -/
def Lw (μ : Measure S05.D) (b : ℝ) : Measure RecursiveInput := μ.prod ((levelLaw b).prod freshTreeUniforms)

/-- Marked root disk, field; the fractions below `k`. -/
def rc (k : ℕ) (w : RecursiveInput) : (MarkedD × Fld dWin) × (Node → ℝ) := ((freshMarked w.1 (w.2.2 []), w.2.1), tl k w.2.2)

variable {μ : Measure S05.D} [IsFiniteMeasure μ]

theorem rc_law (k : ℕ) (b : ℝ) : MeasurePreserving (rc k) (Lw μ b) (((mkd μ).prod (levelLaw b)).prod freshTreeUniforms) := by
  have := level_prob b
  have s1 : MeasurePreserving (fun U : Node → ℝ => (U [], tl k U)) freshTreeUniforms (un.prod freshTreeUniforms) :=
    ⟨(measurable_pi_apply _).prodMk (measurable_tl k), split_tree k⟩
  have s2 := (MeasurePreserving.id (levelLaw b)).prod s1
  have s3 := (measurePreserving_prodAssoc (levelLaw b) un freshTreeUniforms).symm
  have s4 := (Measure.measurePreserving_swap (μ := levelLaw b) (ν := un)).prod (MeasurePreserving.id freshTreeUniforms)
  have s5 := (MeasurePreserving.id μ).prod (s4.comp (s3.comp s2))
  have s6 := (measurePreserving_prodAssoc μ (un.prod (levelLaw b)) freshTreeUniforms).symm
  have s7 : MeasurePreserving (fun w : S05.D × (ℝ × Fld dWin) => ((freshMarked w.1 w.2.1, w.2.2) : MarkedD × Fld dWin))
      (μ.prod (un.prod (levelLaw b))) ((mkd μ).prod (levelLaw b)) :=
    ⟨(P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd, fresh_map μ b⟩
  have s8 := (s7.prod (MeasurePreserving.id freshTreeUniforms)).comp (s6.comp s5)
  exact s8

/-- Disk, fraction, field of the root. -/
theorem root_law (b : ℝ) : MeasurePreserving (fun w : RecursiveInput => (w.1, w.2.2 [], w.2.1)) (Lw μ b) (μ.prod (un.prod (levelLaw b))) := by
  have := level_prob b
  have s1 : MeasurePreserving (fun U : Node → ℝ => U []) freshTreeUniforms un := measurePreserving_eval_infinitePi _ _
  exact (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap.comp ((MeasurePreserving.id (levelLaw b)).prod s1))

/-- The input of the child. -/
def sub {n : ℕ} {M : Measure Cs} (D : Data n M) (b : ℝ) (k : ℕ) (w : RecursiveInput) : RecursiveInput :=
  (D.h (signedSample b (rc k w).1), D.fld b (rc k w).1, (rc k w).2)

/-- The law of the disk of the child on the event `K`. -/
def kl {n : ℕ} {M : Measure Cs} (D : Data n M) (μ : Measure S05.D) (b : ℝ) (K : Set Cs) : Measure S05.D :=
  (((mkd μ).prod (levelLaw b)).restrict (signedSample b ⁻¹' K)).map fun w => D.h (signedSample b w)

instance kl_fin {n : ℕ} {M : Measure Cs} (D : Data n M) (b : ℝ) (K : Set Cs) : IsFiniteMeasure (kl D μ b K) := by
  have := level_prob b
  unfold kl; infer_instance

/-- **One step.** -/
theorem step_law (H : S44.Q13_transport) (hf : S44.Q13_fresh) (hκ : ∀ᵐ d ∂mkd μ, P112.Marks d) {n : ℕ} {b : ℝ}
    (D : Data n ((mkd μ).prod critLaw)) {b' : ℝ} {K : Set Cs} (mK : MeasurableSet K) (hK : K ⊆ D.E b b') (k : ℕ) :
    MeasurePreserving (sub D b k) ((Lw μ b).restrict {w | signedSample b (rc k w).1 ∈ K}) (Lw (kl D μ b K) b') := by
  have := level_prob b
  have := level_prob b'
  have ms := sample_meas H b
  have mA := ms mK
  have s1 := (rc_law (μ := μ) k b).restrict_preimage (mA.prod MeasurableSet.univ)
  have e1 : (((mkd μ).prod (levelLaw b)).prod freshTreeUniforms).restrict ((signedSample b ⁻¹' K) ×ˢ univ) =
      (((mkd μ).prod (levelLaw b)).restrict (signedSample b ⁻¹' K)).prod freshTreeUniforms := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e1] at s1
  have s2 : MeasurePreserving (fun w => (D.h (signedSample b w), D.fld b w)) (((mkd μ).prod (levelLaw b)).restrict (signedSample b ⁻¹' K))
      ((kl D μ b K).prod (levelLaw b')) := ⟨(D.mh.comp ms).prodMk (D.mfld H b), kid_law H hf hκ D b b' mK hK⟩
  have s3 := (measurePreserving_prodAssoc (kl D μ b K) (levelLaw b') freshTreeUniforms).comp ((s2.prod (MeasurePreserving.id freshTreeUniforms)).comp s1)
  have e2 : rc k ⁻¹' ((signedSample b ⁻¹' K) ×ˢ univ) = {w | signedSample b (rc k w).1 ∈ K} := by
    ext w; simp
  rw [e2] at s3
  exact s3

end CriticalFK.P475
