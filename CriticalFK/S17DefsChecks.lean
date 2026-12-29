import CriticalFK.S17DefsShortcuts
import CriticalFK.S12DefsObservations

/-! Small compiled truth tests, including empty tests, constant paths, zero
budgets, and the zero-edge case that would otherwise make the reader vacuous. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- S17's consecutive itinerary is read by the owner's S12 buffered test;
there is no second observation array or second variational passage operator. -/
def PortInstruction.buffered {X : Type*} (p : PortInstruction X) : S12.BufferedTest X where
  ports := p.segments + 1
  port := p.port
  confinement := ⋃ i, p.tube i
  subpaths := (List.finRange p.segments).map (fun i => (i.castSucc, i.succ, p.tube i))

theorem buffered_ports {X : Type*} (p : PortInstruction X) :
    p.buffered.ports = p.segments + 1 := rfl

example : Nonempty (PassageData Unit (P02.disk 0 1) (fun _ => Unit)) :=
  ⟨constantPassage ⟨0, by simp [P02.disk]⟩⟩

theorem constantPassage_units {O : Window} (x : O) : (constantPassage x).PositiveUnits := by
  intro j
  norm_num [constantPassage]

theorem constantPassage_mesh {O : Window} (x : O) :
    VanishingEdgeMesh (constantPassage x) () := by
  intro ε hε
  apply Eventually.of_forall
  intro j w hw a ha
  simp [constantPassage] at ha

theorem constantPassage_measurable {O : Window} (x : O) :
    MeasurableReader (constantPassage x) := by
  refine ⟨fun _ => inferInstance, ?_, ?_, ?_, ?_⟩
  · intro j w
    simp [constantPassage]
  · exact fun _ _ => measurable_const
  · exact fun _ _ _ => measurable_const
  · exact fun _ _ _ => measurable_const

theorem constantPassage_protected {O : Window} (x : O) :
    Protected (constantPassage x) () id (fun _ => ()) {x} x x := by
  refine ⟨strictMono_id, isCompact_singleton, by simp, by simp,
    fun _ => trivial, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
  intro V hV hsub
  apply Eventually.of_forall
  intro j z hz
  rcases hz with ⟨t, rfl⟩
  exact hsub (by simp [constantPassage])

theorem constantPassage_certificate {O : Window} (x : O) :
    ProtectedCertificate (constantPassage x) () {x} x x 0 := by
  refine ⟨constantRecord x, constantRecord_coherent x, ?_⟩
  intro n s hs hs0 hs1 V hV ε η hε hη
  apply Eventually.of_forall
  intro j
  refine ⟨(), fun _ => 0, trivial, monotone_const, rfl, rfl, ?_, ?_⟩
  · intro a
    simpa [constantPassage, constantRecord] using hε
  · intro a b hab
    refine ⟨trivial, ?_, ?_⟩
    · intro z hz
      rcases hz with ⟨t, rfl⟩
      exact (hV a b hab).2 (by simp [constantPassage, constantRecord])
    · simp [constantPassage, PassageData.cost, constantRecord]

theorem constantPassage_budget {O : Window} (x : O) (U : Set O) (hx : x ∈ U) :
    CertificateBudget (constantPassage x) () U x x 0 :=
  ⟨{x}, isCompact_singleton, by simpa using hx, constantPassage_certificate x⟩

theorem certificateBudget_mono {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (U V : Set O) (x y : O) (t : ℝ≥0) (hUV : U ⊆ V)
    (h : CertificateBudget E ω U x y t) : CertificateBudget E ω V x y t := by
  rcases h with ⟨K, hK, hKU, hcert⟩
  exact ⟨K, hK, hKU.trans hUV, hcert⟩

theorem lower_zero {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : PassageData Ω O W) (D : Ω → P02.Distance O) : Lower μ E D 0 :=
  Filter.Eventually.of_forall (fun ω => lowerAt_zero E (D ω) ω)

theorem finiteLower_zero {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : PassageData Ω O W) (D : Ω → P02.Distance O) : finiteLower μ E D 0 :=
  ⟨0, rfl, lower_zero μ E D⟩

theorem finiteUpper_not_top {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : PassageData Ω O W) (D : Ω → P02.Distance O) : ¬ finiteUpper μ E D ∞ := by
  rintro ⟨C, hC, _⟩
  exact ENNReal.coe_ne_top hC

theorem upper_zero_measure {Ω O W} [MeasurableSpace Ω]
    (E : PassageData Ω O W) (D : Ω → P02.Distance O) (C : ℝ≥0) :
    Upper 0 E D C := by simp [Upper]

theorem surrounds_requires_positive_hole {O : Window} (γ : C(unitInterval, O))
    (z : ℂ) (r R : ℝ) (hr : r ≤ 0) : ¬ Surrounds γ z r R := by
  intro h
  exact (not_lt_of_ge hr) h.2.1

theorem traverses_constant_impossible {O : Window} (x : O)
    (g : S15.ShellGeometry) (s : S15.Shell) (h : g.inner < g.outer)
    (hs : 0 < s.radius) : ¬ Traverses g s (ContinuousMap.const _ x) := by
  intro ht
  have h' := mul_lt_mul_of_pos_right h hs
  exact (not_le_of_gt h') (ht.2.1.trans ht.1)

theorem constantPassage_traversal {O : Window} (x : O) (j : ℕ)
    (g : S15.ShellGeometry) (s : S15.Shell) (h : g.inner < g.outer)
    (hs : 0 < s.radius) : traversalCost (constantPassage x) () j g s = ∞ := by
  simp [traversalCost, constantPassage, traverses_constant_impossible x g s h hs]

theorem covers_empty {O : Window} (g : S15.ShellGeometry) (r : ℝ) :
    Covers (O := O) g ∅ ∅ r := by simp [Covers]

theorem upperCover_empty {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (D : P02.Distance O) (g : S15.ShellGeometry) (r a K ξ : ℝ) :
    UpperCover E ω D g ∅ ∅ r a K ξ := by simp [UpperCover, Covers]

theorem lowerCover_empty {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (D : P02.Distance O) (g : S15.ShellGeometry) (r b k ξ : ℝ) :
    LowerCover E ω D g ∅ ∅ r b k ξ := by simp [LowerCover, Covers]

theorem absenceCover_empty {Ω O W} (E : PassageData Ω O W) (ω : Ω)
    (D : P02.Distance O) (g : S15.ShellGeometry) (r d δ a b ξ : ℝ) (c : ℝ≥0) :
    AbsenceCover E ω D g ∅ ∅ r d δ a b ξ c := by simp [AbsenceCover, Covers]

theorem highLabels_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (event : ℤ → Set Ω) (α q : ℝ) : HighLabels μ event α q 0 ∅ := by
  simp [HighLabels, S15.GoodLabels]

theorem emptyLedger_upper {O : Window} (D : P02.Distance O) (γ : C(unitInterval, O))
    (S : Finset S15.Shell) (a ξ : ℝ) : UpperLedger D γ S emptyLedger a ξ := by
  refine ⟨emptyLedger_ordered, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  have hz : (∑ i : Fin 0, (Fin.elim0 i : ℝ≥0∞)) = 0 :=
    Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
  change (∑ i : Fin 0, (Fin.elim0 i : ℝ≥0∞)) ≤ _
  rw [hz]
  exact bot_le

theorem subsequence_cost {Ω O W} (E : PassageData Ω O W) (r : ℕ → ℕ)
    (ω : Ω) (n : ℕ) (w : W (r n)) : (E.subsequence r).cost ω n w = E.cost ω (r n) w := rfl

theorem halfRectangle_disjoint_faces (R : HalfRectangle) (h : 0 < R.width) :
    Disjoint (R.face false) (R.face true) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have h0 : R.along z = 0 := hz.2
  have h1 : R.along z = R.width := hz'.2
  exact (ne_of_gt h) (h1.symm.trans h0)

theorem scale_offset_zero (ξ : ℝ) : S18.weight ξ 0 = 1 := S18.weight_zero ξ

#print axioms constantPassage_certificate
#print axioms constantPassage_ordered
#print axioms F_U
#print axioms windingCost
#print axioms S18.A
end CriticalFK.S17
