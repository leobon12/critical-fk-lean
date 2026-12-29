import CriticalFK.P1758Read

/-! P1758: the list of loops in the ring, with lengths, read from both fields in the ring; it is right at every place. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1602 CriticalFK.P1761 CriticalFK.P557 CriticalFK.S15
open S10 (WallSample AuxiliaryField LocalAuxiliaryField Occurs walls ValidSystem Enumerates unmarked scalarPullback localField
  auxiliaryLaw PreliminaryCoupling preliminaryLaw selectedWall)
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

abbrev Reader := LocalAuxiliaryField protoWindow → AuxiliaryField

/-- The loop with number j among the walls read in the ring. -/
def loopAt (R : Reader) (δ : Local) (j : ℕ) : Loop := (selectedWall (walls false (R δ.2)) j).loop

def Present (R : Reader) (δ : Local) (j : ℕ) : Prop :=
  (walls false (R δ.2) j).isSome = true ∧ (loopAt R δ j).trace ⊆ onSphere protoWindow

/-- Its length, zero if it is not there. -/
def lengthAt (R : Reader) (Λ : Fld protoWindow × Loop → ℝ) (δ : Local) (j : ℕ) : ℝ :=
  if Present R δ j then Λ (δ.1,loopAt R δ j) else 0

theorem loopAt_measurable (hh : S10.U6_1h) {R : Reader} (hR : Measurable R) (j : ℕ) : Measurable fun δ => loopAt R δ j :=
  P209.measurable_loop.comp ((P203.measurable_selectedWall j).comp ((hh false).1.1.comp (hR.comp measurable_snd)))

theorem present_measurable (hh : S10.U6_1h) {R : Reader} (hR : Measurable R) (j : ℕ) : MeasurableSet {δ | Present R δ j} := by
  have h1 : Measurable fun δ : Local => walls false (R δ.2) j :=
    (measurable_pi_apply j).comp ((hh false).1.1.comp (hR.comp measurable_snd))
  have ho : IsOpen (onSphere protoWindow) := OnePoint.isOpen_image_coe.2 protoWindow.isOpen
  exact (h1 P204.measurableSet_isSome).inter (loopAt_measurable hh hR j (P606.measurableSet_trace_subset ho))

theorem lengthAt_measurable (hh : S10.U6_1h) {R : Reader} (hR : Measurable R) {Λ : Fld protoWindow × Loop → ℝ}
    (hΛ : Measurable Λ) (j : ℕ) : Measurable fun δ => lengthAt R Λ δ j :=
  Measurable.ite (present_measurable hh hR j) (hΛ.comp (measurable_fst.prodMk (loopAt_measurable hh hR j))) measurable_const

/-- Both fields of a surface, from place and sample. -/
def fieldsOf (r : Place × WallSample) : Fields := (shift (ST2.localField 2 r.1.1.1.1) r.1.2,r.2.1)

/-- The list is right at the place p. -/
structure Right (R : Reader) (Λ : Fld protoWindow × Loop → ℝ) (ℓ : ST2.State × Loop → ℝ) (r : Place × WallSample)
    (p : Option GridCode) : Prop where
  there : ∀ j, Present R (near p (fieldsOf r)) j → ∃ i : Occurrence r.1.1.2, occurrenceLoop i = (loopAt R (near p (fieldsOf r)) j).map (move p) ∧
    lengthAt R Λ (near p (fieldsOf r)) j = 2 ^ label p * (Real.exp r.1.2 * ℓ (r.1.1.1,occurrenceLoop i))
  all : ∀ i : Occurrence r.1.1.2, (occurrenceLoop i).trace ⊆ move p '' onSphere protoWindow →
    ∃ j, Present R (near p (fieldsOf r)) j ∧ occurrenceLoop i = (loopAt R (near p (fieldsOf r)) j).map (move p)
  once : ∀ j k, Present R (near p (fieldsOf r)) j → Present R (near p (fieldsOf r)) k →
    (loopAt R (near p (fieldsOf r)) j).trace = (loopAt R (near p (fieldsOf r)) k).trace → j = k

theorem present_occurs {R : Reader} {δ : Local} {j : ℕ} (h : (walls false (R δ.2) j).isSome = true) :
    walls false (R δ.2) j = some (selectedWall (walls false (R δ.2)) j) := by
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h
  rw [selectedWall, hW]; rfl

theorem map_symm_map (f : ST3.Sphere ≃ₜ ST3.Sphere) (L : Loop) : (L.map f.symm).map f = L := by
  rw [← P38.loop_map_trans, Homeomorph.symm_trans_self, P38.loop_map_refl]

theorem map_map_symm (f : ST3.Sphere ≃ₜ ST3.Sphere) (L : Loop) : (L.map f).map f.symm = L := by
  rw [← P38.loop_map_trans, Homeomorph.self_trans_symm, P38.loop_map_refl]

/-- The auxiliary field at the place p. -/
def moved (p : Option GridCode) (J : AuxiliaryField) : AuxiliaryField :=
  scalarPullback ⊤ ⊤ (fun w => zp p + (rp p : ℂ) * w) (localField ⊤ J)

/-- What the walls of J must satisfy at p. -/
def WallsRight (R : Reader) (p : Option GridCode) (J : AuxiliaryField) : Prop :=
  P208.SameLoops (P1018.mapSystem (move p).symm (walls false J)) (walls false (moved p J)) ∧
    P801.SameContainedWalls (onSphere protoWindow) (walls false (moved p J)) (walls false (R (localField protoWindow (moved p J)))) ∧
    ValidSystem false (walls false (R (localField protoWindow (moved p J))))

theorem wallsRight_ae (hD : MovedWalls) {R : Reader} (hR : ∀ᵐ J ∂auxiliaryLaw,
      P801.SameContainedWalls (onSphere protoWindow) (walls false J) (walls false (R (localField protoWindow J))) ∧
        ValidSystem false (walls false (R (localField protoWindow J)))) : ∀ᵐ J ∂auxiliaryLaw, ∀ p, WallsRight R p J := by
  refine ae_all_iff.2 fun p => ?_
  have h0 : (rp p : ℂ) ≠ 0 := by exact_mod_cast (rp_pos p).ne'
  obtain ⟨h1, h2⟩ := P705.affine_field (zp p) h0
  rw [← h2] at hR
  filter_upwards [hD (zp p) (rp p) (rp_pos p), ae_of_ae_map h1.aemeasurable hR] with J k1 k2
  exact ⟨by rw [move_similar]; exact k1,k2⟩

theorem right_of {R : Reader} {Λ : Fld protoWindow × Loop → ℝ} {ℓ : ST2.State × Loop → ℝ} {r : Place × WallSample}
    {p : Option GridCode} (h1 : WallsRight R p r.2.1) (h2 : P1761.Fits' r.2) (h3 : r.1.1.2 = unmarked r.2.2)
    (h4 : ∀ i : Occurrence r.1.1.2, (occurrenceLoop i).trace ⊆ move p '' onSphere protoWindow →
      Λ ((near p (fieldsOf r)).1,(occurrenceLoop i).map (move p).symm) =
        2 ^ label p * (Real.exp r.1.2 * ℓ (r.1.1.1,occurrenceLoop i))) : Right R Λ ℓ r p := by
  have e : (near p (fieldsOf r)).2 = localField protoWindow (moved p r.2.1) := by rw [near_zoom]; rfl
  set δ := near p (fieldsOf r) with hδ
  obtain ⟨m1, m2, m3⟩ := h1
  rw [← e] at m2 m3
  obtain ⟨g1, g2, g3⟩ := h2
  rw [← h3] at g3
  have ht : ∀ j, Present R δ j → ∃ i : Occurrence r.1.1.2, occurrenceLoop i = (loopAt R δ j).map (move p) := fun j hj => by
    obtain ⟨V, hV, hs⟩ := m2.2 _ ⟨j, present_occurs hj.1⟩ hj.2
    obtain ⟨U, ⟨n, hU⟩, hUV⟩ := m1.2 V hV
    obtain ⟨U₀, hU₀, rfl⟩ := (P1063.mapSystem_eq_some _).1 hU
    obtain ⟨W, hW, hWU⟩ := g2.2 U₀ ⟨n, hU₀⟩
    obtain ⟨i, hi⟩ := occurs_loop g3 hW (by rw [hWU]; exact (g1.1 U₀ ⟨n, hU₀⟩).1.1)
    refine ⟨i, ?_⟩
    have e2 : loopAt R δ j = U₀.loop.map (move p).symm := (hs.1.symm.trans hUV.symm)
    rw [e2, map_symm_map, hi, hWU]
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun j k hj hk hjk => ?_⟩
  · obtain ⟨i, hi⟩ := ht j hj
    refine ⟨i, hi, ?_⟩
    rw [← h4 i (by rw [hi, P38.loop_map_trace]; exact image_mono hj.2), hi, map_map_symm, lengthAt, ite_eq_left hj]
  · obtain ⟨V, hV, hVi⟩ := P706.occurrence_wall g3 i
    obtain ⟨U, ⟨n, hU⟩, hVU⟩ := g2.1 V hV
    obtain ⟨X, hX, hUX⟩ := m1.1 _ ⟨n, (P1063.mapSystem_eq_some _).2 ⟨U, hU, rfl⟩⟩
    have e2 : X.loop = (occurrenceLoop i).map (move p).symm := by rw [← hUX, ← hVi, hVU]; rfl
    have hX' : X.loop.trace ⊆ onSphere protoWindow := by
      rw [e2, P38.loop_map_trace]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨y', hy', rfl⟩ := hi hy
      rwa [Homeomorph.symm_apply_apply]
    obtain ⟨Y, ⟨j, hj⟩, hs⟩ := m2.1 X hX hX'
    have e3 : loopAt R δ j = X.loop := by
      have : selectedWall (walls false (R δ.2)) j = Y := by rw [selectedWall, hj]; rfl
      rw [loopAt, this]; exact hs.1.symm
    exact ⟨j, ⟨by rw [hj]; rfl, by rw [e3]; exact hX'⟩, by rw [e3, e2, map_symm_map]⟩
  · refine m3.2.1 j k _ _ (present_occurs hj.1) (present_occurs hk.1) ?_
    by_contra hne
    have hd := m3.2.2.2 _ _ ⟨j, present_occurs hj.1⟩ ⟨k, present_occurs hk.1⟩ hne
    have hjk' : (selectedWall (walls false (R δ.2)) j).loop.trace = (selectedWall (walls false (R δ.2)) k).loop.trace := hjk
    rw [hjk', disjoint_self] at hd
    exact (range_nonempty _ : (selectedWall (walls false (R δ.2)) k).loop.trace.Nonempty).ne_empty hd

theorem right_ae (H : WallInputs) (hD : MovedWalls) {R : Reader} (hR : ∀ᵐ J ∂auxiliaryLaw,
      P801.SameContainedWalls (onSphere protoWindow) (walls false J) (walls false (R (localField protoWindow J))) ∧
        ValidSystem false (walls false (R (localField protoWindow J)))) {Λ : Fld protoWindow × Loop → ℝ} {ℓ : ST2.State × Loop → ℝ}
    (hΛ : ∀ (z : ℂ) (r τ : ℝ) (hr : 0 < r), MarkFree (Metric.closedBall (z + r * 10) (4 * r)) →
      ∀ᵐ X ∂sphereLoops.prod (gaussianReal 0 1), ∀ i : Occurrence X.1.2,
        (occurrenceLoop i).trace ⊆ similar z r hr '' onSphere protoWindow →
          Λ (restrictField protoWindow (seen z r τ X),(occurrenceLoop i).map (similar z r hr).symm) =
            Real.exp τ * (Real.exp X.2 * ℓ (X.1.1,occurrenceLoop i)))
    {S : Measure Place} [IsProbabilityMeasure S] (hS : S ≪ sphereLoops.prod (gaussianReal 0 1)) :
    ∀ᵐ r ∂S ⊗ₘ addedKernel, r.1.1.2 = unmarked r.2.2 ∧ ∀ p, Valid p → Right R Λ ℓ r p := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of H.cle H.six.1).1
  have h1 := added_ae H.cle H.six.1 (p := fun w => (∀ p, WallsRight R p w.1) ∧ P1761.Fits' w) (fun Q hQ => by
    have h2 := wallsRight_ae hD hR
    rw [← hQ.2.1] at h2
    exact (ae_of_ae_map measurable_fst.aemeasurable h2).and (P1761.coupled_fits H hQ)) hS
  have h3 : ∀ᵐ X ∂S, ∀ p, Valid p → ∀ i : Occurrence X.1.2, (occurrenceLoop i).trace ⊆ move p '' onSphere protoWindow →
      Λ (restrictField protoWindow (seen (zp p) (rp p) (τp p) X),(occurrenceLoop i).map (move p).symm) =
        2 ^ label p * (Real.exp X.2 * ℓ (X.1.1,occurrenceLoop i)) := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : Valid p
    · refine hS.ae_le ((hΛ (zp p) (rp p) (τp p) (rp_pos p) (free_similar hp)).mono fun X hX _ i hi => ?_)
      rw [move_similar] at hi ⊢
      rw [hX i hi, τp, Real.exp_nat_mul, Real.exp_log two_pos]
    · exact ae_of_all _ fun _ h => absurd h hp
  filter_upwards [h1, P599.ae_fst_compProd S addedKernel h3] with r k1 k2
  refine ⟨k1.1, fun p hp => right_of (k1.2.1 p) k1.2.2 k1.1 fun i hi => ?_⟩
  have e : (near p (fieldsOf r)).1 = restrictField protoWindow (seen (zp p) (rp p) (τp p) r.1) := by rw [near_zoom]; rfl
  rw [e]; exact k2 p hp i hi

end CriticalFK.P1758
