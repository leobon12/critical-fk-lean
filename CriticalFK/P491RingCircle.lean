import CriticalFK.P491RingCoordinates
import CriticalFK.P491PlacedLoops

/-! A central ring parametrized in its exact cyclic order. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P491
open S48 S03 ST1 P70 P84 ST3

def ringCoordinate {m : ℕ} (a : (Fin m × Bool) × unitInterval) : AddCircle (m : ℝ) :=
  circleCoordinate a.1.1 (ringParameter a.1.2 a.2)

lemma ringCoordinate_continuous {m : ℕ} : Continuous (@ringCoordinate m) := by
  apply continuous_prod_of_discrete_left.mpr
  intro a
  change Continuous (fun s => (((a.1.val : ℝ) + (ringParameter a.2 s).val : ℝ) : AddCircle (m : ℝ)))
  exact AddCircle.continuous_mk' _ |>.comp
    (continuous_const.add (continuous_subtype_val.comp (ringParameter_continuous a.2)))

lemma ringCoordinate_surjective {m : ℕ} (hm : 0 < m) :
    Function.Surjective (@ringCoordinate m) := by
  intro z
  obtain ⟨⟨i,s⟩,hs⟩ := circleCoordinate_surjective hm z
  obtain ⟨⟨b,r⟩,hr⟩ := ringParameter_surjective s
  exact ⟨((i,b),r),by simpa [ringCoordinate,hr] using hs⟩

lemma ringCircle_exists {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {m : ℕ} (hm : 0 < m) (q : (Fin m × Bool) × unitInterval → Y)
    (hq : Continuous q) (hs : Function.Surjective q)
    (hf : ∀ a b, q a = q b ↔ ringCoordinate a = ringCoordinate b) :
    ∃ e : ST3.LoopCircle ≃ₜ Y, ∀ a,
      e (((a.1.1.val : ℝ) + (ringParameter a.1.2 a.2).val) / m : ℝ) = q a := by
  obtain ⟨f,hfc,hfcomp⟩ := compact_factor hq hs ringCoordinate_continuous
    (fun a b h => (hf a b).mp h)
  have heq (a) : f (q a) = ringCoordinate a := congrFun hfcomp a
  have hfi : Function.Injective f := by
    intro x y h
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := hs y
    exact (hf a b).mpr (by rwa [heq,heq] at h)
  have hfs : Function.Surjective f := by
    intro z
    obtain ⟨a,ha⟩ := ringCoordinate_surjective hm z
    exact ⟨q a,(heq a).trans ha⟩
  letI : CompactSpace Y := isCompact_univ_iff.mp (by
    rw [← Set.image_univ_of_surjective hs]
    exact isCompact_univ.image hq)
  let e : Y ≃ₜ AddCircle (m : ℝ) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi,hfs⟩) hfc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let scale := AddCircle.homeomorphAddCircle (1 : ℝ) (m : ℝ) one_ne_zero hm'
  refine ⟨scale.trans e.symm,fun a => ?_⟩
  apply e.injective
  change e (e.symm (scale _)) = f (q a)
  rw [Homeomorph.apply_symm_apply,heq]
  change scale (↑_) = _
  rw [AddCircle.homeomorphAddCircle_apply_mk]
  unfold ringCoordinate circleCoordinate
  congr 1
  field_simp

section
variable {D E B X : S08.Filling} {w : List Bool}
  {e : I01.FaceDart D.2 E.2 w.length ≃ DiskDart B.2}
  (he : IsJoin B (I01.faceFlip D.2 E.2) (I01.faceNext D.2 E.2 w)
    (I01.faceCrossed D.2 E.2) (.inl (.inr false)) e)
  {f : DiskDart B.2 → DiskDart X.2} (hf : DiskEmbedding B X f)
  (H : Frame X) (k : Fin w.length)

lemma centralCircle_exists :
    ∃ e : ST3.LoopCircle ≃ₜ LoopTrace (representative H.cap.sample.1) (centralLoop he hf H k),
      ∀ i b s, e (((i.val : ℝ) + (ringParameter b s).val) / w.length : ℝ) =
        ringSegment he hf H k ((i,b),s) := by
  haveI := flagSphere_t2 (representative H.cap.sample.1).1.val
  obtain ⟨e,hs⟩ := ringCircle_exists (Nat.zero_lt_of_lt k.isLt)
    (ringSegment he hf H k) (ringSegment_continuous he hf H k)
    (ringSegment_surjective he hf H k)
    (fun a b => ringSegment_coordinate he hf H k a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2)
  exact ⟨e,fun i b s => hs ((i,b),s)⟩

def centralCircle : ST3.LoopCircle ≃ₜ LoopTrace (representative H.cap.sample.1) (centralLoop he hf H k) :=
  (centralCircle_exists he hf H k).choose

lemma centralCircle_segment (i : Fin w.length) (b : Bool) (s : unitInterval) :
    centralCircle he hf H k (((i.val : ℝ) + (ringParameter b s).val) / w.length : ℝ) =
      ringSegment he hf H k ((i,b),s) := (centralCircle_exists he hf H k).choose_spec i b s

def centralTour : ST3.ParametrizedLoop :=
  ⟨fun t => H.place (centralCircle he hf H k t).val,
    H.place.continuous.comp (continuous_subtype_val.comp (centralCircle he hf H k).continuous)⟩

lemma centralTour_loop : ST3.loopOf (centralTour he hf H k) = ST3.loopOf (H.tour (centralLoop he hf H k)) := by
  apply P192.loopOf_eq_of_range
  · exact H.place.injective.comp (Subtype.val_injective.comp (centralCircle he hf H k).injective)
  · exact (H.tour_spec _).1
  · rw [(H.tour_spec _).2]
    change range ((H.place ∘ Subtype.val) ∘ centralCircle he hf H k) = _
    rw [(centralCircle he hf H k).surjective.range_comp,range_comp,Subtype.range_coe]

end
end CriticalFK.P491
