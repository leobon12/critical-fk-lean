import CriticalFK.P517Finite
import CriticalFK.P513Sphere
import CriticalFK.P539Read
import CriticalFK.P186Arrays

/-! P517: areas and loops of the uniformized maps converge to the companions of the same coupling (pp. 150, 180). -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace CriticalFK.P517
open S09 ST3

variable {X : ℕ → FiniteSample} {H : ∀ j, Source (X j) ≃ₜ ST3.Sphere} {F : ℕ → ST3.Sphere ≃ₜ ST3.Sphere}
  {m : ST3.Sphere ≃ₜ ST3.Sphere}

/-- The coordinates read the uniformization through the placement. -/
def Reads (X : ℕ → FiniteSample) (H : ∀ j, Source (X j) ≃ₜ ST3.Sphere) (F : ℕ → ST3.Sphere ≃ₜ ST3.Sphere) : Prop :=
  ∀ j p, F j (H j p) = ST4.uniformization (ST1.representative (X j).2.1).1 (X j).2.2 p

theorem area_limit (hF : Reads X H F) (hu : TendstoUniformly (fun j => F j) m atTop) {μ ν : ST2.SphereProbability}
    (ha : FiniteWeakly (fun j => placedArea (X j) (H j)) (μ : Measure ST3.Sphere))
    (hν : (ν : Measure ST3.Sphere) = (μ : Measure ST3.Sphere).map m) :
    Tendsto (fun j => ST4.embeddedArea (ST1.representative (X j).2.1).1 (X j).2.2) atTop (𝓝 ν) := by
  refine (P186.finiteWeakly_iff _ _).1 ?_
  have e (j : ℕ) : (ST4.embeddedArea (ST1.representative (X j).2.1).1 (X j).2.2 : Measure ST3.Sphere) =
      (placedArea (X j) (H j)).map (F j) := by
    rw [ST4.embeddedArea_exact_of P266.FiniteMeasureFacts_holds, ← P192.placed_trans]
    change (ST1.area _).map _ = (ST1.area _).map _
    congr 1
    funext p
    exact (hF j p).symm
  simp only [hν, e]
  exact P352.area_transfer hu ha

theorem tour_moved (hF : Reads X H F) {j : ℕ} {η : ParametrizedLoop} {i : SourceLoop (X j)}
    (h : Function.Injective η ∧ range η = H j ''
      ST1.interfaceTrace (ST1.representative (X j).2.1).1.val (ST1.representative (X j).2.1).2 i) :
    loopOf (P266.ring (ST1.representative (X j).2.1).1 (ST1.representative (X j).2.1).2 (X j).2.2 i) =
      (loopOf η).map (F j) := by
  rw [← P539.moved_loop]
  have h1 := P539.moved_spec (F j) h
  refine P266.loop_of_trace (P266.ring_injective _ _ _ _) h1.1 ?_
  refine (P266.ring_range _ _ _ _).trans (Eq.trans ?_ h1.2.symm)
  exact image_congr fun p _ => (hF j p).symm

theorem loops_limit (hF : Reads X H F) (hu : TendstoUniformly (fun j => F j) m atTop) {y : SphereSample}
    (hl : FullLoopComparison X y H) :
    Tendsto (fun j => ST4.loopCollection (ST1.representative (X j).2.1).1 (ST1.representative (X j).2.1).2 (X j).2.2)
      atTop (𝓝 (mapCollection m y.1.2)) := by
  obtain ⟨η, hη, h4⟩ := hl
  rw [collection_tendsto_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := P352.modulus hu hε
  obtain ⟨e', he'⟩ := mapCollection_spec m y.1.2
  filter_upwards [hmod, h4 (δ / 2) (half_pos hδ)] with n hn hn'
  obtain ⟨A, B, f, h5, h7, h8⟩ := hn'
  have hhalf : δ / 2 < δ := half_lt_self hδ
  let M := (ST1.representative (X n).2.1).1
  let C := (ST1.representative (X n).2.1).2
  have hL : ST4.loopCollection M C (X n).2.2 = finiteCollection ((Finset.univ :
      Finset (ST1.Interface M.val C)).val.map (P266.ringLoop M C (X n).2.2)) := by
    unfold ST4.loopCollection
    rw [P266.finiteLoops_eq]
  change ∃ _, _
  rw [hL]
  obtain ⟨e, he⟩ := P266.occurrence_equiv (P266.ringLoop M C (X n).2.2)
  have he2 (i) : occurrenceLoop i = (loopOf (η n (e i))).map (F n) :=
    (he i).trans (tour_moved hF (hη n (e i)))
  refine ⟨⟨e ⁻¹' A, e'.symm ⁻¹' B, (e.subtypeEquiv fun _ => Iff.rfl).trans
    (f.trans (e'.symm.subtypeEquiv fun _ => Iff.rfl).symm)⟩, fun i => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · have h9 := (h5 ⟨e i.val, i.property⟩).1.trans hhalf
    change dLoop (occurrenceLoop i.val) (occurrenceLoop (e' (f ⟨e i.val, i.property⟩).val)) ≤ ε
    rw [he2, he']
    exact P352.dLoop_map_le hε.le (fun x y hxy => (hn x y hxy).1) h9
  · rw [he2]
    exact P352.diameter_map_le hε.le (fun x y hxy => (hn x y hxy).2.1) ((h7 _ hi).trans_lt hhalf)
  · obtain ⟨j, rfl⟩ := e'.surjective j
    refine (congrArg Loop.diameter (he' j)).le.trans ?_
    refine P352.diameter_map_le hε.le (fun x y hxy => (hn x y hxy).2.2) ((h8 j fun h => hj ?_).trans_lt hhalf)
    exact (congrArg (· ∈ B) (e'.symm_apply_apply j)).mpr h

/-- The companions on the same coupling, from the convergence of the coordinates and the law of the loops. -/
theorem companions_of (hc : S02.CLE4SphereLaw) {Ω : Type} [MeasurableSpace Ω] (x : I01.SpatialData Ω)
    (hx : I01.IsSpatialExtraction x)
    (hl : ∀ᵐ ω ∂x.law, TendstoUniformly (fun j => x.coordinate ω j)
      (S16.prescribedNormalization (x.marks ω)) atTop) (D : ST2.DGMetric) (c : ℝ) :
    (I01.jointExtraction x D c).Companions x.law := by
  obtain ⟨hm, hlaw⟩ := P513.NormalizedSphereLaw_of hc Ω x hx
  have hi : Measurable I01.identifiedTriple :=
    (P418.state_fst.comp measurable_fst).prodMk ((P418.state_snd.comp measurable_fst).prodMk measurable_snd)
  refine ⟨P418.state_snd.comp hm.fst, hm.snd, ?_, ?_⟩
  · change x.law.map (I01.identifiedTriple ∘ x.target) = _
    rw [← Measure.map_map hi hm, hlaw]
    rfl
  · filter_upwards [hl, hx.2.2.2.2.2] with ω h1 h2
    have hF : Reads (x.unmarked ω) (x.placement ω) (x.coordinate ω) := fun j p => by
      rw [coordinate_spec]
      exact congrArg _ ((x.placement ω j).symm_apply_apply p)
    exact ⟨area_limit hF h1 h2.2.2.1 (P49.reembeddedArea_exact _ _), loops_limit hF h1 h2.2.2.2.1⟩

end CriticalFK.P517
