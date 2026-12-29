import CriticalFK.P465Stage
import CriticalFK.P465Layer

/-! P465: up to null sets the record of the path up to an earlier stopping time belongs to the past of a later one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (SignedRecord signedStopPast signedPast)

variable {c : ℝ} {x y : ℂ}

/-- The stopped record, as a map. -/
def stopMap (τ : SignedRecord → ℝ≥0) (e : SignedRecord) : ℝ≥0 × (ℝ≥0 → ℂ × Layer) :=
  (τ e, fun s => (e.geometry.full (min s (τ e)), e.revealed (min s (τ e))))

theorem stopMap_meas (τ : SignedRecord → ℝ≥0) : Measurable[signedStopPast τ] (stopMap τ) := comap_measurable _

/-- **An earlier stopping time is a function of the past of the later one.** -/
theorem earlier {σ τ : SignedRecord → ℝ≥0} (hσ : AEStop c x y σ)
    (hle : ∀ᵐ J ∂levelLaw c, σ (signedExploration c x y J) ≤ τ (signedExploration c x y J)) :
    ∃ σ' : SignedRecord → ℝ≥0, Measurable[signedStopPast τ] σ' ∧
      ∀ᵐ J ∂levelLaw c, σ' (signedExploration c x y J) = σ (signedExploration c x y J) := by
  have key : ∀ q : ℝ≥0, ∃ E, MeasurableSet[signedStopPast τ] E ∧
      ∀ᵐ J ∂levelLaw c, σ (signedExploration c x y J) ≤ q ↔ signedExploration c x y J ∈ E := by
    intro q
    obtain ⟨A, ⟨C, hC, rfl⟩, e⟩ := hσ.2 q
    let φ : ℝ≥0 × (ℝ≥0 → ℂ × Layer) → (ℝ≥0 → ℂ × Layer) := fun p s => p.2 (min s q)
    have hφ : Measurable φ := measurable_pi_iff.2 fun s => (measurable_pi_apply (min s q)).comp measurable_snd
    refine ⟨stopMap τ ⁻¹' ({p | p.1 < q} ∪ φ ⁻¹' C), stopMap_meas τ ((measurable_fst measurableSet_Iio).union (hφ hC)), ?_⟩
    filter_upwards [e, hle] with J e1 e2
    rcases lt_or_ge (τ (signedExploration c x y J)) q with k | k
    · exact ⟨fun _ => Or.inl k, fun _ => e2.trans k.le⟩
    · rw [e1]
      have e3 : φ (stopMap τ (signedExploration c x y J)) = fun s : ℝ≥0 => ((signedExploration c x y J).geometry.full (min s q),
          (signedExploration c x y J).revealed (min s q)) := by
        funext s
        show ((signedExploration c x y J).geometry.full (min (min s q) _), _) = _
        have : min (min s q) (τ (signedExploration c x y J)) = min s q := min_eq_left ((min_le_right _ _).trans k)
        simp only [this]
      constructor
      · intro h; refine Or.inr ?_
        show φ (stopMap τ (signedExploration c x y J)) ∈ C
        rw [e3]; exact h
      · rintro (h | h)
        · exact absurd h (not_lt.2 k)
        · have h' : φ (stopMap τ (signedExploration c x y J)) ∈ C := h
          rw [e3] at h'; exact h'
  choose E hE e using fun q : ℕ => key (S05.rationalTime q)
  refine ⟨fun r => (⨅ q : ℕ, if r ∈ E q then (S05.rationalTime q : ℝ≥0∞) else ⊤).toNNReal, ?_, ?_⟩
  · refine ENNReal.measurable_toNNReal.comp ?_
    exact Measurable.iInf fun q => Measurable.ite (hE q) measurable_const measurable_const
  · filter_upwards [ae_all_iff.2 e] with J e1
    set r := signedExploration c x y J
    have h : (⨅ q : ℕ, if r ∈ E q then (S05.rationalTime q : ℝ≥0∞) else ⊤) = (σ r : ℝ≥0∞) := by
      refine le_antisymm (le_of_forall_gt fun b hb => ?_) (le_iInf fun q => ?_)
      · obtain ⟨u, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
        obtain ⟨t, ⟨h3, h4⟩, q, rfl⟩ := rational_dense.inter_open_nonempty (Ioo (σ r) u) isOpen_Ioo
          (nonempty_Ioo.2 (ENNReal.coe_lt_coe.1 h1))
        refine (iInf_le _ q).trans_lt ?_
        rw [ite_eq_left ((e1 q).1 h3.le)]
        exact (ENNReal.coe_lt_coe.2 h4).trans h2
      · split_ifs with hq
        · exact ENNReal.coe_le_coe.2 ((e1 q).2 hq)
        · exact le_top
    show (⨅ q : ℕ, if r ∈ E q then (S05.rationalTime q : ℝ≥0∞) else ⊤).toNNReal = σ r
    rw [h, ENNReal.toNNReal_coe]

/-- The values of the path at rational times before `t`. -/
def pathTo (e : SignedRecord) (t : ℝ≥0) : (ℕ → ℂ) × ℝ≥0 :=
  (fun q => if S05.rationalTime q ≤ t then e.geometry.full (S05.rationalTime q) else 0, t)

theorem pathTo_meas (hT : Q13_transport) {τ : SignedRecord → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun J => pathTo (signedExploration c x y J) (τ (signedExploration c x y J)) := by
  have mF := meas_sig hT c x y
  have mg : Measurable fun J => (signedExploration c x y J).geometry :=
    (measurable_fst.comp (comap_measurable (fun e : SignedRecord => (e.geometry, e.revealed)))).comp mF
  have ht := hτ.comp mF
  refine Measurable.prodMk (measurable_pi_iff.2 fun q => ?_) ht
  exact Measurable.ite (measurableSet_le measurable_const ht) ((P106.measurable_full _).comp mg) measurable_const

/-- **The records of the first stages belong to the past of the stage `n`.** -/
theorem records {ς : ℝ≥0 → SignedRecord → ℝ≥0} (h1 : ∀ s, AEStop c x y (ς s))
    (h2 : ∀ᵐ J ∂levelLaw c, StrictMono fun s => ς s (signedExploration c x y J)) (n : ℕ) :
    ∃ W : SignedRecord → ℕ → (ℕ → ℂ) × ℝ≥0, Measurable[signedStopPast (ς n)] W ∧ ∀ᵐ J ∂levelLaw c, ∀ m : ℕ,
      W (signedExploration c x y J) m =
        if m ≤ n then pathTo (signedExploration c x y J) (ς m (signedExploration c x y J)) else (0, 0) := by
  have h3 : ∀ m : ℕ, m ≤ n → ∀ᵐ J ∂levelLaw c, ς m (signedExploration c x y J) ≤ ς n (signedExploration c x y J) := fun m hm => by
    filter_upwards [h2] with J hJ using hJ.monotone (Nat.cast_le.2 hm)
  have key : ∀ m : ℕ, ∃ Z : SignedRecord → (ℕ → ℂ) × ℝ≥0, Measurable[signedStopPast (ς n)] Z ∧ ∀ᵐ J ∂levelLaw c,
      Z (signedExploration c x y J) =
        if m ≤ n then pathTo (signedExploration c x y J) (ς m (signedExploration c x y J)) else (0, 0) := by
    intro m
    by_cases hm : m ≤ n
    · obtain ⟨σ, mσ, eσ⟩ := earlier (h1 m) (h3 m hm)
      let φ : ℝ≥0 × (ℝ≥0 × (ℝ≥0 → ℂ × Layer)) → (ℕ → ℂ) × ℝ≥0 := fun p =>
        (fun q => if S05.rationalTime q ≤ p.1 then (p.2.2 (S05.rationalTime q)).1 else 0, p.1)
      have hφ : Measurable φ := by
        refine Measurable.prodMk (measurable_pi_iff.2 fun q => ?_) measurable_fst
        exact Measurable.ite (measurable_fst measurableSet_Ici)
          ((measurable_pi_apply (S05.rationalTime q)).comp measurable_snd.snd).fst measurable_const
      have hp : Measurable[signedStopPast (ς n)] fun e => (σ e, stopMap (ς n) e) := Measurable.prodMk mσ (stopMap_meas _)
      refine ⟨fun e => φ (σ e, stopMap (ς n) e), hφ.comp hp, ?_⟩
      · filter_upwards [eσ, h3 m hm] with J e1 e2
        rw [ite_eq_left hm]
        refine Prod.ext (funext fun q => ?_) e1
        simp only [φ, e1, pathTo, stopMap]
        split_ifs with hq
        · rw [min_eq_left (hq.trans e2)]
        · rfl
    · exact ⟨fun _ => (0, 0), measurable_const, ae_of_all _ fun _ => (ite_eq_right hm).symm⟩
  choose Z hZ eZ using key
  exact ⟨fun e m => Z m e, (@measurable_pi_iff _ _ _ (signedStopPast (ς n)) _ _).2 hZ, ae_all_iff.2 eZ⟩

/-- These records determine the exploration. -/
theorem paths_determine {ς : ℝ≥0 → SignedRecord → ℝ≥0} {J J' : Fld dWin}
    (G : Good (chordField c x y J) (signedExploration c x y J).geometry)
    (G' : Good (chordField c x y J') (signedExploration c x y J').geometry) (H : Long ς (signedExploration c x y J))
    (e : ∀ n : ℕ, pathTo (signedExploration c x y J) (ς n (signedExploration c x y J)) =
      pathTo (signedExploration c x y J') (ς n (signedExploration c x y J'))) :
    geo c x y J = geo c x y J' := by
  refine geometry_determined G.nice G.tour G'.nice G'.tour ?_
  refine Continuous.ext_on rational_dense G.steady.1 G'.steady.1 ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨n, hn⟩ := H (S05.rationalTime q)
  have e2 : ς n (signedExploration c x y J) = ς n (signedExploration c x y J') := congrArg Prod.snd (e n)
  have e1 := congrFun (congrArg Prod.fst (e n)) q
  simp only [pathTo] at e1
  rwa [← e2, ite_eq_left hn.le, ite_eq_left hn.le] at e1

end CriticalFK.P465
