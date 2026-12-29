import CriticalFK.P965Defs
import CriticalFK.P548Plan
import CriticalFK.P551Plan
import CriticalFK.P1115

/-! P965: from the settled readings to `P551.Gap4`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P965
open I01 S08

theorem signature_length (a b : List (ℕ × ℕ)) (rev : Bool) :
    (transportSignature a b rev).length = (transportValues a b rev).length := by simp [transportSignature]

/-- Pieces which are neither sweeps nor slices create no interface. -/
theorem quiet_port {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {i k : ℕ}
    (hq : ∀ r, (mosaicRequests h)[i]? = some r → r.isSweep = false ∧ r.isChunk = false) :
    chartInterface x P h m (i, true, k) = [] := by
  have hget : (finiteMosaicPieces x P h m)[i]? =
      ((mosaicRequests h)[i]?).map fun r => readMosaicPiece x P (mosaicRequests h) m i r := by
    simp [finiteMosaicPieces, List.getElem?_zipIdx, Function.comp_def]
  unfold chartInterface
  dsimp only
  rw [hget]
  cases hr : (mosaicRequests h)[i]? with
  | none => rfl
  | some r =>
    obtain ⟨h1, h2⟩ := hq r hr
    have ho : (readMosaicPiece x P (mosaicRequests h) m i r).outputs = [] := by
      cases r with
      | sweep => cases h1
      | face => cases h2
      | chunk => cases h2
      | central => cases h2
      | fresh => rfl
      | terminal => rfl
      | bridge a ε =>
        have hr : (readMosaicPiece x P (mosaicRequests h) m i (.bridge a ε)).request = .bridge a ε := by
          simp only [readMosaicPiece]; split <;> rfl
        simp only [MosaicPiece.outputs, hr]
    simp [ho]

theorem quiet_read {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {s t : BoundaryPort}
    (hq : chartInterface x P h m s = []) : transportRead x P h m s t = (false, []) := by
  simp [transportRead, hq, transportReversed, transportSignature, transportValues]

def rowsOf (s t : BoundaryPort) (q : Bool × List (ℕ × ℤ)) : List SlotRowQuery :=
  (List.range q.2.length).flatMap fun r => [.transport s t q.1 r, .threshold s t q.1 r]

theorem rows_read (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (g : List ℕ) :
    transportRows x P h m g = ((g.flatMap (piecePorts · true)).map fun s =>
      ((g.flatMap (piecePorts · false)).map fun t => rowsOf s t (transportRead x P h m s t)).flatten).flatten := by
  simp only [transportRows, rowsOf, transportRead, signature_length, List.flatMap_def]

theorem output_port {g : List ℕ} {s : BoundaryPort} (h : s ∈ g.flatMap (piecePorts · true)) : ∃ i k, s = (i, true, k) := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
  simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem input_port {g : List ℕ} {s : BoundaryPort} (h : s ∈ g.flatMap (piecePorts · false)) : ∃ i k, s = (i, false, k) := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
  simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨_, _, rfl⟩

variable {Ω : Type} [MeasurableSpace Ω]

theorem boundary_fixed {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks}
    (hT : ∀ i k i' k', Fixed fun j => transportRead (X j) (P j) h m (i, true, k) (i', false, k'))
    (hE : ∀ r q last, Fixed fun j => place (portLabels (X j) (P j) h m) r q last) (groups : List (List ℕ)) :
    Fixed fun j => P551.boundaryType (finiteChartCode (X j) (P j) h m groups) := by
  refine Fixed.prod ?_ (Fixed.prod ?_ ?_)
  · exact signature_fixed (bs := fun j => portLabels (X j) (P j) h m) (n := (chartPorts h true ++ chartPorts h false).length)
      (fun j => by simp [portLabels]) fun r _ q _ b => hE r q b
  · have h1 : Fixed fun j => (chartPorts h true).map fun s => (chartPorts h false).map fun t =>
        (transportRead (X j) (P j) h m s t).2 := by
      refine .list _ fun s hs => .list _ fun t ht => ?_
      obtain ⟨i, k, rfl⟩ := output_port (g := List.range (mosaicRequests h).length) hs
      obtain ⟨i', k', rfl⟩ := input_port (g := List.range (mosaicRequests h).length) ht
      exact (hT i k i' k').map Prod.snd
    exact (h1.map List.flatten).of_eventually (.of_forall fun j => by
      simp only [finiteChartCode, List.flatMap_def]; rfl)
  · refine .list _ fun g _ => ?_
    have h1 : Fixed fun j => (g.flatMap (piecePorts · true)).map fun s =>
        ((g.flatMap (piecePorts · false)).map fun t => rowsOf s t (transportRead (X j) (P j) h m s t)).flatten := by
      refine .list _ fun s hs => Fixed.map (.list _ fun t ht => ?_) List.flatten
      obtain ⟨i, k, rfl⟩ := output_port hs
      obtain ⟨i', k', rfl⟩ := input_port ht
      exact (hT i k i' k').map (rowsOf _ _)
    exact ((h1.map List.flatten).map fun l => (g.flatMap (pieceRows h) ++ l).dedup).of_eventually
      (.of_forall fun j => by rw [rows_read])

theorem transports_all (h1 : TransportsFixed MosaicRequest.isSweep) (h2 : TransportsFixed MosaicRequest.isChunk)
    (p : PrimaryData Ω) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 → ∀ i k i' k',
      Fixed fun j => transportRead (p.finite j z.1) (p.scale j) h z.2 (i, true, k) (i', false, k') := by
  filter_upwards [h1 Ω p hp hm h, h2 Ω p hp hm h] with z a b hz i k i' k'
  by_cases hs : ∃ r, (mosaicRequests h)[i]? = some r ∧ r.isSweep = true
  · obtain ⟨r, hr, hs⟩ := hs; exact a hz i r k i' k' hr hs
  by_cases hc : ∃ r, (mosaicRequests h)[i]? = some r ∧ r.isChunk = true
  · obtain ⟨r, hr, hc⟩ := hc; exact b hz i r k i' k' hr hc
  push Not at hs hc
  exact ⟨(false, []), .of_forall fun j => quiet_read (quiet_port fun r hr =>
    ⟨by simpa using hs r hr, by simpa using hc r hr⟩)⟩

theorem measurable_eventually {α : Type*} [MeasurableSpace α] {A : ℕ → α → Prop} (h : ∀ j, MeasurableSet {z | A j z}) :
    MeasurableSet {z | ∀ᶠ j in atTop, A j z} := by
  have : {z | ∀ᶠ j in atTop, A j z} = ⋃ N : ℕ, ⋂ j : ℕ, ⋂ _ : N ≤ j, {z | A j z} := by
    ext z; simp [eventually_atTop]
  rw [this]
  exact .iUnion fun N => .iInter fun j => .iInter fun _ => h j

/-- Admissibility settles, also for the product of the laws of samples and marks. -/
theorem admissible_settles (h1 : P548.Gap1) (h2 : P548.Gap2) (p : PrimaryData Ω) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 ∨
      ∀ᶠ j in atTop, ¬ finiteMosaicAdmissible (p.finite j z.1) (p.scale j) h z.2 := by
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hf : ∀ j, Measurable (p.finite j) := fun j => by
    rcases hp with hp | ⟨n, hp⟩
    · exact (hp.2.1 j).2.1
    · exact (hp.2.2.1 j).1
  have hA : ∀ j, MeasurableSet {z : Ω × MosaicMarks | finiteMosaicAdmissible (p.finite j z.1) (p.scale j) h z.2} := fun j =>
    ((P1115.admissible_measurable (p.scale j) h).comp (((hf j).comp measurable_fst).prodMk measurable_snd)).setOf
  have hS : MeasurableSet {z : Ω × MosaicMarks | eventuallyAdmissible p z.1 h z.2 ∨
      ∀ᶠ j in atTop, ¬ finiteMosaicAdmissible (p.finite j z.1) (p.scale j) h z.2} :=
    (measurable_eventually hA).union (measurable_eventually fun j => (hA j).compl)
  rw [Measure.ae_prod_iff_ae_ae hS]
  filter_upwards [P548.settled_of h1 h2 hp hm h] with ω hω
  filter_upwards [hω] with m hω
  by_cases hq : ∃ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m
  · exact .inl (hω.2 hq)
  · exact .inr (not_frequently.1 hq)

theorem gap4_of_parts (h1 : P548.Gap1) (h2 : P548.Gap2) (hs : TransportsFixed MosaicRequest.isSweep)
    (hc : TransportsFixed MosaicRequest.isChunk) (he : EndsFixed) : CriticalFK.P551.Gap4 := by
  intro Ω _ p hp hm h groups
  filter_upwards [admissible_settles h1 h2 p hp hm h, transports_all hs hc p hp hm h, he Ω p hp hm h] with z a b c
  exact a.imp_left fun hz => ⟨hz, boundary_fixed (b hz) (c hz) groups⟩

end CriticalFK.P965
