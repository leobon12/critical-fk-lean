import CriticalFK.P475Geom

/-! P475, part 17: **one step along the tree with the whole past.** The past is a random variable with values in `Ω`; the rooted disk is a
function `m` of the past; the field of the node is free and independent of the past, and so are the later fractions. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked Node freshTreeUniforms RecursiveInput LaunchState cutReadout)
open S44 (levelLaw critLaw signedSample cutConst cutField inheritedConstant initialLaunch childLaunch branchInField)

/-! ## Addresses -/

/-- The fractions below the address `v`. -/
def sh (v : Node) (U : Node → ℝ) : Node → ℝ := fun a => U (v ++ a)

theorem sh_nil (v : Node) (U : Node → ℝ) : sh v U [] = U v := congrArg U (List.append_nil v)

theorem tl_sh (v : Node) (k : ℕ) (U : Node → ℝ) : tl k (sh v U) = sh (v ++ [k]) U :=
  funext fun a => congrArg U (by simp : v ++ (k :: a) = (v ++ [k]) ++ a)

variable {pk : Pick}

theorem desc_snoc (U : Node → ℝ) (k : ℕ) : ∀ (r : Node) (a : Node) (o : Option LaunchState), desc pk U a o (r ++ [k]) =
    (desc pk U a o r).bind fun st => (pk st.branch k).map fun ch => childLaunch st ch (U (a ++ r ++ [k]))
  | r, _, none => by cases r <;> rfl
  | [], a, some s => by
    simp only [List.nil_append, desc, Option.bind_some, List.append_nil]
    cases h : pk s.branch k with
    | none => rfl
    | some ch => rfl
  | j :: r, a, some s => by
    simp only [List.cons_append, desc]
    cases h : pk s.branch j with
    | none => rfl
    | some ch =>
      have := desc_snoc U k r (a ++ [j]) (some (childLaunch s ch (U (a ++ [j]))))
      simpa using this

/-- **The last step.** -/
theorem nd_snoc (c : ℝ) (w : RecursiveInput) (v : Node) (k : ℕ) : nd pk c w (v ++ [k]) =
    (nd pk c w v).bind fun st => (pk st.branch k).map fun ch => childLaunch st ch (w.2.2 (v ++ [k])) := desc_snoc _ _ _ _ _

/-! ## Laws -/

section Laws
variable {Ω : Type} [MeasurableSpace Ω] (κ : Measure Ω) [IsFiniteMeasure κ]

theorem split_law (b : ℝ) (k : ℕ) : MeasurePreserving
    (fun q : Ω × (Fld dWin × (Node → ℝ)) => (((q.1, q.2.2 []), q.2.1), tl k q.2.2)) (κ.prod ((levelLaw b).prod freshTreeUniforms))
      (((κ.prod un).prod (levelLaw b)).prod freshTreeUniforms) := by
  have := level_prob b
  have s1 : MeasurePreserving (fun U : Node → ℝ => (U [], tl k U)) freshTreeUniforms (un.prod freshTreeUniforms) :=
    ⟨(measurable_pi_apply _).prodMk (measurable_tl k), split_tree k⟩
  have s2 := (MeasurePreserving.id (levelLaw b)).prod s1
  have s3 := (measurePreserving_prodAssoc (levelLaw b) un freshTreeUniforms).symm
  have s4 := (Measure.measurePreserving_swap (μ := levelLaw b) (ν := un)).prod (MeasurePreserving.id freshTreeUniforms)
  have s5 := (MeasurePreserving.id κ).prod (s4.comp (s3.comp s2))
  have s6 := (measurePreserving_prodAssoc κ (un.prod (levelLaw b)) freshTreeUniforms).symm
  have s7 := (measurePreserving_prodAssoc κ un (levelLaw b)).symm.prod (MeasurePreserving.id freshTreeUniforms)
  exact s7.comp (s6.comp s5)

/-- The marked disk, from the past and the fraction. -/
def mk1 (m : Ω → S05.D) (q : Ω × ℝ) : MarkedD := freshMarked (m q.1) q.2

variable {m : Ω → S05.D}

theorem mk1_meas (mm : Measurable m) : Measurable (mk1 m) :=
  P229.measurable_fresh.comp ((mm.comp measurable_fst).prodMk measurable_snd)

theorem mk1_law (mm : Measurable m) : (κ.prod un).map (mk1 m) = mkd (κ.map m) := by
  have h := Measure.map_prod_map κ un mm measurable_id
  rw [Measure.map_id] at h
  unfold mkd
  rw [h, Measure.map_map P229.measurable_fresh (mm.prodMap measurable_id)]
  rfl

theorem mk1_prod (mm : Measurable m) (b : ℝ) : ((κ.prod un).prod (levelLaw b)).map (Prod.map (mk1 m) id) = (mkd (κ.map m)).prod (levelLaw b) := by
  have := level_prob b
  have h := Measure.map_prod_map (κ.prod un) (levelLaw b) (mk1_meas mm) measurable_id
  rw [Measure.map_id, mk1_law κ mm] at h
  exact h.symm

variable {κ}

theorem mk1_marks (mm : Measurable m) (h : ∀ᵐ d ∂mkd (κ.map m), P112.Marks d) : ∀ᵐ q ∂κ.prod un, P112.Marks (mk1 m q) :=
  ae_pull (mk1_meas mm) (mk1_law κ mm) h

/-- The event, on the past with the geometry. -/
def ev (m : Ω → S05.D) (K : Set Cs) : Set ((Ω × ℝ) × Geometry) := {q | (mk1 m q.1, q.2) ∈ K}

theorem ev_meas (mm : Measurable m) {K : Set Cs} (mK : MeasurableSet K) : MeasurableSet (ev m K) :=
  (((mk1_meas mm).comp measurable_fst).prodMk measurable_snd) mK

/-- The law of the next past, on the event `K`. -/
def nk (κ : Measure Ω) (m : Ω → S05.D) (b : ℝ) (K : Set Cs) : Measure ((Ω × ℝ) × Geometry) :=
  (((κ.prod un).prod (levelLaw b)).restrict (smp (mk1 m) b ⁻¹' ev m K)).map (smp (mk1 m) b)

instance nk_fin (b : ℝ) (K : Set Cs) : IsFiniteMeasure (nk κ m b K) := by
  have := level_prob b
  unfold nk; infer_instance

variable {𝒳 : Type} [MeasurableSpace 𝒳] {P : Measure 𝒳} {Z : 𝒳 → Ω × (Fld dWin × (Node → ℝ))} {b : ℝ} {n : ℕ}

/-- Past with the fraction of the node, and field. -/
def pf (Z : 𝒳 → Ω × (Fld dWin × (Node → ℝ))) (x : 𝒳) : (Ω × ℝ) × Fld dWin := (((Z x).1, (Z x).2.2 []), (Z x).2.1)

theorem pf_law (hZ : MeasurePreserving Z P (κ.prod ((levelLaw b).prod freshTreeUniforms))) (k : ℕ) :
    MeasurePreserving (fun x => (pf Z x, tl k (Z x).2.2)) P (((κ.prod un).prod (levelLaw b)).prod freshTreeUniforms) := (split_law κ b k).comp hZ

theorem pf_mark (mm : Measurable m) (hZ : MeasurePreserving Z P (κ.prod ((levelLaw b).prod freshTreeUniforms))) :
    MeasurePreserving (fun x => (mk1 m (pf Z x).1, (pf Z x).2)) P ((mkd (κ.map m)).prod (levelLaw b)) := by
  have := level_prob b
  have s1 : MeasurePreserving (pf Z) P ((κ.prod un).prod (levelLaw b)) := measurePreserving_fst.comp (pf_law hZ 0)
  exact (show MeasurePreserving (Prod.map (mk1 m) id) ((κ.prod un).prod (levelLaw b)) _ from
    ⟨(mk1_meas mm).prodMap measurable_id, mk1_prod κ mm b⟩).comp s1

/-- **The law of the next past, field and fractions.** -/
theorem next_law (H : S44.Q13_transport) (hf : S44.Q13_fresh) (mm : Measurable m) (hκ : ∀ᵐ d ∂mkd (κ.map m), P112.Marks d)
    (hZ : MeasurePreserving Z P (κ.prod ((levelLaw b).prod freshTreeUniforms))) (D : Data n ((mkd (κ.map m)).prod critLaw)) {b' : ℝ}
    {K : Set Cs} (mK : MeasurableSet K) (hK : K ⊆ D.E b b') (k : ℕ) :
    MeasurePreserving (fun x => (smp (mk1 m) b (pf Z x), D.fld b (mk1 m (pf Z x).1, (pf Z x).2), tl k (Z x).2.2))
      (P.restrict {x | signedSample b (mk1 m (pf Z x).1, (pf Z x).2) ∈ K}) ((nk κ m b K).prod ((levelLaw b').prod freshTreeUniforms)) := by
  have := level_prob b
  have := level_prob b'
  have m1 := mk1_meas mm
  have ms := meas_smp H m1 b
  have mE := ev_meas mm mK
  have mA := ms mE
  have s1 := (pf_law hZ k).restrict_preimage (mA.prod MeasurableSet.univ)
  have e1 : (((κ.prod un).prod (levelLaw b)).prod freshTreeUniforms).restrict ((smp (mk1 m) b ⁻¹' ev m K) ×ˢ univ) =
      (((κ.prod un).prod (levelLaw b)).restrict (smp (mk1 m) b ⁻¹' ev m K)).prod freshTreeUniforms := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e1] at s1
  have h := past_law H hf (κ := κ.prod un) m1 (mk1_marks mm hκ) (by rw [mk1_law κ mm]) D b b' mE (fun q hq => hK hq)
  have s2 : MeasurePreserving (fun w => (smp (mk1 m) b w, D.fld b (mk1 m w.1, w.2)))
      (((κ.prod un).prod (levelLaw b)).restrict (smp (mk1 m) b ⁻¹' ev m K)) ((nk κ m b K).prod (levelLaw b')) :=
    ⟨ms.prodMk ((D.mfld H b).comp (meas_in m1)), h⟩
  have s3 := (measurePreserving_prodAssoc (nk κ m b K) (levelLaw b') freshTreeUniforms).comp ((s2.prod (MeasurePreserving.id freshTreeUniforms)).comp s1)
  have e2 : (fun x => (pf Z x, tl k (Z x).2.2)) ⁻¹' ((smp (mk1 m) b ⁻¹' ev m K) ×ˢ univ) =
      {x | signedSample b (mk1 m (pf Z x).1, (pf Z x).2) ∈ K} := by
    ext x; exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  rw [e2] at s3
  exact s3

/-- The disk of the child is near the critical disks. -/
theorem next_near (H : S44.Q13_transport) (mm : Measurable m) (hκ : ∀ᵐ d ∂mkd (κ.map m), P112.Marks d) {ρ' : Measure ℝ}
    (h : ∀ F, Tst F → (∀ᵐ d ∂ρ'.bind (S05.K 2), F d = 0) →
      ∀ᵐ w ∂(mkd (κ.map m)).prod (levelLaw b), ∀ n ch, kidm b w n = some ch → OK ch.disk ∧ F ch.disk = 0)
    (D : Data n ((mkd (κ.map m)).prod critLaw)) {b' : ℝ} {K : Set Cs} (mK : MeasurableSet K) (hK : K ⊆ D.E b b') :
    Near ρ' ((nk κ m b K).map fun q => D.h (mk1 m q.1, q.2)) := by
  have := level_prob b
  have m1 := mk1_meas mm
  have ms := meas_smp H m1 b
  have mh : Measurable fun q : (Ω × ℝ) × Geometry => D.h (mk1 m q.1, q.2) := D.mh.comp ((m1.comp measurable_fst).prodMk measurable_snd)
  have h1 := near_kid H hκ h D mK hK
  have mp : Measurable (Prod.map (mk1 m) (id : Fld dWin → Fld dWin)) := m1.prodMap measurable_id
  have e : (nk κ m b K).map (fun q => D.h (mk1 m q.1, q.2)) =
      (((mkd (κ.map m)).prod (levelLaw b)).restrict (signedSample b ⁻¹' K)).map fun w => D.h (signedSample b w) := by
    have mg : Measurable fun w : MarkedD × Fld dWin => D.h (signedSample b w) := D.mh.comp (sample_meas H b)
    unfold nk
    rw [Measure.map_map mh ms, ← mk1_prod κ mm b, Measure.restrict_map mp (sample_meas H b mK), Measure.map_map mg mp]
    rfl
  rw [e]; exact h1

end Laws

/-- The chart of a child. -/
theorem data_chart (H : S44.Q13_transport) {κ : Measure MarkedD} [IsFiniteMeasure κ] (hκ : ∀ᵐ d ∂κ, P112.Marks d) {n : ℕ}
    (D : Data n (κ.prod critLaw)) (b : ℝ) : ∀ᵐ w ∂κ.prod (levelLaw b), ∀ ch, kidm b w n = some ch → ch.chart = D.C (signedSample b w) := by
  filter_upwards [ae_pull (sample_meas H b) (sample_law H b κ hκ) D.chart] with w hw ch hc
  have e : kidm b w n = (rawCut 2 (signedSample b w).1 (signedSample b w).2 n).map
      (pinchChild 2 (signedSample b w).1 (signedSample b w).2) := rfl
  rw [e] at hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
  exact hw x hx

end CriticalFK.P475
