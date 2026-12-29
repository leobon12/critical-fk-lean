import CriticalFK.P221UnusedCharts

/-! Local finite readouts require bounded relative depth on used charts
only. Unused charts are added back through their two trivial domain cases. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem finite_graphLevels_of_histories {d : DepthReader} (hd : IsGraphDepth d)
    {T : Type*} (J : ExtensionArray) (roots : ℕ → ℕ) (origins : ℕ → ℤ)
    (C : T → UnroutedCaller) (copy : T → ℕ) (O : Set ℂ)
    (hf : (range (fun s n => (pt ⁻¹' wallSublevel d (J s) (roots s)
      (origins s) n) ∩ O)).Finite)
    (hb : (range (fun t => ((C t).depth : ℤ) - origins (copy t))).Finite) :
    (range (fun t k => callerGraphLevel (comparisonWalls (J (copy t)))
      (roots (copy t)) (C t) k ∩ O)).Finite := by
  let read (p : (ℤ → Set ℂ) × ℤ) (k : Fin 3) := O \ p.1 (p.2 + (k.val : ℤ))
  apply ((hf.prod hb).image read).subset
  rintro _ ⟨t, rfl⟩
  refine ⟨(_, _), ⟨⟨copy t, rfl⟩, ⟨t, rfl⟩⟩, funext fun k => ?_⟩
  dsimp only [read]
  have he : ((C t).depth : ℤ) - origins (copy t) + (k.val : ℤ) =
      (((C t).depth + k.val : ℕ) : ℤ) - origins (copy t) := by push_cast; ring
  rw [he, wallSublevel_eq_fullWallBall hd]
  ext x
  simp only [callerGraphLevel, mem_sdiff, mem_inter_iff, mem_compl_iff]
  tauto

theorem finite_used_graphLevels_of_bounds {d : DepthReader} (hd : IsGraphDepth d)
    {T : Type*} (J : ExtensionArray) (roots : ℕ → ℕ) (origins : ℕ → ℤ)
    (C : T → UnroutedCaller) (copy : T → ℕ) (O : Set ℂ) (lower upper : ℤ)
    (hf : (range (fun s n => (pt ⁻¹' wallSublevel d (J s) (roots s)
      (origins s) n) ∩ O)).Finite)
    (hb : ∀ t, UsesChart (C t) O → lower ≤ ((C t).depth : ℤ) - origins (copy t) ∧
      ((C t).depth : ℤ) - origins (copy t) ≤ upper) :
    (range (fun t : {t // UsesChart (C t) O} => fun k =>
      callerGraphLevel (comparisonWalls (J (copy t.val)))
        (roots (copy t.val)) (C t.val) k ∩ O)).Finite := by
  have hdepth : (range (fun t : {t // UsesChart (C t) O} =>
      ((C t.val).depth : ℤ) - origins (copy t.val))).Finite := by
    apply (finite_Icc lower upper).subset
    rintro _ ⟨t, rfl⟩
    exact hb t.val t.property
  exact finite_graphLevels_of_histories hd J roots origins
    (fun t : {t // UsesChart (C t) O} => C t.val) (fun t => copy t.val) O hf hdepth

/-- The full complementary level can be arbitrary on an unused chart.
Only the actual caller domain and its two traces are relevant there. -/
theorem finite_geometry_with_unused_charts {T : Type*}
    (C : T → UnroutedCaller) (G : T → Fin 3 → Set ℂ) (x : T → ℂ)
    (V B O : Window) (hVB : V ≤ B) (hBO : B ≤ O)
    (hO : IsPreconnected (points O))
    (hG : ∀ t k, IsOpen (G t k))
    (hmono : ∀ t (k : Fin 2), G t ⟨k.val + 1, by omega⟩ ⊆ G t 0)
    (hD : ∀ t, points (C t).node.domain = connectedComponentIn (G t 0) (x t))
    (hT : ∀ t (k : Fin 2), stageTrace (C t) k =
      frontier (points (C t).node.domain) ∪
        (points (C t).node.domain \ G t ⟨k.val + 1, by omega⟩))
    (hlocal : (range (fun t : {t // UsesChart (C t) (points O)} =>
      fun k => G t.val k ∩ points O)).Finite)
    (hcross : ∀ t, ¬ closure (points (C t).node.domain) ⊆ points O)
    (hpassD : ∀ t, let A := G t 0 ∩ points O
      (connectedComponentIn A ''
        {y ∈ A ∩ points B | ¬ closure (connectedComponentIn A y) ⊆ points O}).Finite)
    (hpassG : ∀ t (k : Fin 2), let A := G t ⟨k.val + 1, by omega⟩ ∩ points B
      (connectedComponentIn A ''
        {y ∈ A ∩ points V | ¬ closure (connectedComponentIn A y) ⊆ points B}).Finite) :
    (range (fun t => points (C t).node.domain ∩ points B)).Finite ∧
    (range (fun t k => stageTrace (C t) k ∩ points V)).Finite ∧
    (range (fun t k => (points (C t).node.domain \ stageTrace (C t) k) ∩ points B)).Finite := by
  let P (t : T) := UsesChart (C t) (points O)
  let CY (t : {t // P t}) := C t.val
  let GY (t : {t // P t}) := G t.val
  obtain ⟨hdY, htY, _⟩ := finite_geometry_of_nested_complements
    CY GY (fun t => x t.val) V B O hVB hBO
    (fun t => hG t.val) (fun t => hmono t.val) (fun t => hD t.val)
    (fun t => hT t.val) hlocal (fun t => hcross t.val)
    (fun t => hpassD t.val) (fun t => hpassG t.val)
  have hcY := finite_stage_complements_of_nested CY GY B O hBO
    (fun t => hT t.val) hlocal hdY
  let CN (t : {t // ¬ P t}) := C t.val
  let GN (t : {t // ¬ P t}) := G t.val
  have hdN := finite_unused_chart_domains CN GN B O hBO hO
    (fun t => hT t.val) (fun t => t.property)
  have htN : (range (fun t : {t // ¬ P t} =>
      fun k => stageTrace (CN t) k ∩ points V)).Finite := by
    apply (finite_singleton (fun _ : Fin 2 => (∅ : Set ℂ))).subset
    rintro _ ⟨t, rfl⟩
    apply mem_singleton_iff.mpr
    funext k
    exact unused_chart_traces CN GN V O (hVB.trans hBO) hO
      (fun t => hT t.val) (fun t => t.property) t k
  have hcN := finite_unused_chart_complements CN GN B O hBO hO
    (fun t => hT t.val) (fun t => t.property)
  exact ⟨finite_range_of_cases P _ hdY hdN, finite_range_of_cases P _ htY htN,
    finite_range_of_cases P _ hcY hcN⟩

end CriticalFK.P221
