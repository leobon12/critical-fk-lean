import CriticalFK.P570Basic

/-! Pure counting for (9.10): times in finitely many sets, and one entry for each visited code. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

/-- Double counting of the times in finitely many sets. -/
theorem count_time {ι : Type*} (G : Finset ι) (T : ι → Set ℝ) (hT : ∀ c, MeasurableSet (T c)) {P : Set ℝ}
    (hP : MeasurableSet P) {k : ℝ} (hk : ∀ t ∈ P, k ≤ ((G.filter (fun c => t ∈ T c)).card : ℝ)) :
    ENNReal.ofReal k * volume P ≤ ∑ c ∈ G, volume (T c ∩ P) := by
  calc ENNReal.ofReal k * volume P = ∫⁻ _ in P, ENNReal.ofReal k := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ t in P, ∑ c ∈ G, (T c).indicator 1 t := by
        refine setLIntegral_mono' hP fun t ht => ?_
        rw [show (∑ c ∈ G, (T c).indicator (1 : ℝ → ℝ≥0∞) t) = ((G.filter (fun c => t ∈ T c)).card : ℝ≥0∞) by
          simp [indicator_apply, Finset.sum_boole]]
        exact ENNReal.ofReal_le_of_le_toReal (by simpa using hk t ht)
    _ = _ := by
        rw [lintegral_finsetSum _ fun c _ => measurable_one.indicator (hT c)]
        exact Finset.sum_congr rfl fun c _ => by rw [lintegral_indicator_one (hT c), Measure.restrict_apply (hT c)]

/-- The entries contain one entry for each visited code. -/
theorem sum_entries {cs G : Finset S15.GridCode} {n : ℕ} (hG : G ⊆ cs) (a : S15.GridCode → ℕ)
    (ha : ∀ c, a c < n) (w : S15.GridCode → ℝ≥0∞) (f : ℕ → ℝ≥0∞)
    (hf : ∀ c ∈ G, w c ≤ f (Encodable.encode ((c, a c) : VisitEntry))) :
    ∑ c ∈ G, w c ≤ ∑ e ∈ (cs ×ˢ Finset.range n).image (Encodable.encode (α := VisitEntry)), f e := by
  have hj : Function.Injective fun c => Encodable.encode ((c, a c) : VisitEntry) :=
    fun a b h => congrArg Prod.fst (Encodable.encode_injective h)
  refine (Finset.sum_le_sum hf).trans ?_
  rw [← Finset.sum_image (f := f) (g := fun c => Encodable.encode ((c, a c) : VisitEntry)) fun a _ b _ h => hj h]
  refine Finset.sum_le_sum_of_subset fun e he => ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
  exact Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hG hc, Finset.mem_range.2 (ha c)⟩)

theorem inputWeight_sum {X : Type} [MeasurableSpace X] (v : S18.VisitInput X) {S : Finset ℕ} {f : ℕ → ℤ} {z : ℝ}
    (N : ℕ) (h : v.entries N = S) (h' : v.label N = f) (h2 : v.ξ = z) (ω : X) :
    v.inputWeight N ω = ∑ e ∈ S, (v.event ∩ v.hit N e).indicator
      (fun _ => ENNReal.ofReal (S18.weight z (f e))) ω := by
  subst h h' h2; rfl

theorem outputWeight_sum {X : Type} [MeasurableSpace X] (v : S18.VisitInput X) {S : Finset ℕ} {f : ℕ → ℤ} {z : ℝ}
    (N : ℕ) (h : v.entries N = S) (h' : v.label N = f) (h2 : v.ξ = z) (ω : X) :
    v.outputWeight N ω = ∑ e ∈ S, (v.eligible N e).indicator
      (fun _ => ENNReal.ofReal (S18.weight z (f e))) ω := by
  subst h h' h2; rfl

section
variable {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) (N : ℕ)

theorem entries_eq : (visitFamily x ξ D η₀).entries N =
    (((modification x ξ D).2.codes N) ×ˢ Finset.range ((modification x ξ D).1.count + 1)).image
      (Encodable.encode (α := VisitEntry)) := by simp only [visitFamily, visitsWith]

theorem label_eq : (visitFamily x ξ D η₀).label N = fun e => (actualShell (entryOf e).1).label := by
  simp only [visitFamily, visitsWith]

theorem xi_eq : (visitFamily x ξ D η₀).ξ = ξ.val := by simp only [visitFamily, visitsWith]
theorem A_eq : (visitFamily x ξ D η₀).A = (visitWitness x ξ D η₀).A := by simp only [visitFamily, visitsWith]
theorem eta_eq : (visitFamily x ξ D η₀).η = (visitChoice x ξ D η₀).1 := by simp only [visitFamily, visitsWith]
theorem law_eq : (visitFamily x ξ D η₀).inputLaw = ordinaryProposalLaw x := by simp only [visitFamily, visitsWith]
theorem outLaw_eq : (visitFamily x ξ D η₀).outputLaw = ordinaryProposalLaw x := by
  simp only [visitFamily, visitsWith]
theorem event_eq : (visitFamily x ξ D η₀).event =
    measurableCore (ordinaryProposalLaw x) (visitEvent x ξ D η₀) := by simp only [visitFamily, visitsWith]
theorem hit_eq (e : ℕ) : (visitFamily x ξ D η₀).hit N e = measurableCore (ordinaryProposalLaw x)
    (visitHit x ξ D η₀ (entryOf e).1 (entryOf e).2) ∩ (visitErrors x ξ D η₀).2 N := by
  simp only [visitFamily, visitsWith]
theorem relaxed_eq : (visitFamily x ξ D η₀).relaxed N = measurableCore (ordinaryProposalLaw x)
    (relaxedEvent x ξ D η₀ ((visitErrors x ξ D η₀).1 N)) := by simp only [visitFamily, visitsWith]
theorem eligible_eq (e : ℕ) : (visitFamily x ξ D η₀).eligible N e = measurableCore (ordinaryProposalLaw x)
    (visitEligible x ξ D η₀ ((visitErrors x ξ D η₀).1 N) (entryOf e).1) ∩ (visitFamily x ξ D η₀).relaxed N := by
  simp only [visitFamily, visitsWith]
end

end CriticalFK.P570
