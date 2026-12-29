import CriticalFK.P2009Conf
import CriticalFK.P2009Sample
import CriticalFK.P418Finite
import CriticalFK.P73PartialFlip
import CriticalFK.P30Sph

/-! P2009: the charts `P579.ChartFor` of two samples with the map `Core` between their disks: round every point there is a circle of small
radius, over which connected sets in the first chart are small in the second chart (`chart_level`). -/
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace CriticalFK.P2009
open ST1 I01 S03 P490 P579 P1491

section Uncross
variable {n : ℕ+} {M : Decorated n}

theorem half_flags {t t' : Flag n} {p q : Triangle} {i : Fin 3} (h0 : ∀ j, barycentric p j = 0 → j = i)
    (h : pt M t p = pt M t' q) : t' = t ∨ t' = across M.1.val i t := by
  obtain ⟨rfl, hc⟩ := P368.chain_of_eq M.1.val h
  have key : ∀ a b, P368.Chain M.1.val p a b → b = a ∨ b = across M.1.val i a := by
    intro a b hab
    induction hab with
    | rel a b hr => obtain ⟨j, hj, rfl⟩ := hr; rw [h0 j hj]; exact .inr rfl
    | refl a => exact .inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl
      · exact .inl rfl
      · exact .inr (P70.across_involutive _ _ _).symm
    | trans a b c _ _ h1 h2 =>
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl (P70.across_involutive _ _ _)
  exact key _ _ hc

theorem mid_two {i : Fin 3} (hi : i = 2) : ∃ p : Triangle, barycentric p i = 0 ∧ ∀ j, barycentric p j = 0 → j = i := by
  subst hi
  have hm : ((1/2, 0) : ℝ × ℝ) ∈ triangleSet := by unfold triangleSet; norm_num
  refine ⟨⟨(1/2, 0), hm⟩, by simp [barycentric], fun j hj => ?_⟩
  fin_cases j
  · simp [barycentric] at hj; norm_num at hj
  · simp [barycentric] at hj
  · rfl

theorem mid_zero {i : Fin 3} (hi : i = 0) : ∃ p : Triangle, barycentric p i = 0 ∧ ∀ j, barycentric p j = 0 → j = i := by
  subst hi
  have hm : ((1/2, 1/2) : ℝ × ℝ) ∈ triangleSet := by unfold triangleSet; norm_num
  refine ⟨⟨(1/2, 1/2), hm⟩, by simp [barycentric]; try norm_num, fun j hj => ?_⟩
  fin_cases j
  · rfl
  · simp [barycentric] at hj
  · simp [barycentric] at hj

/-- An uncrossed side does not lie in one flag. -/
theorem uncross (q : TutteTriangle M) (t' : Flag n) : ¬ tutteSideTrace M (.inr q) ⊆ range (flagInclusion M.1.val t') := by
  intro h
  set t := triangleFlag M q with ht
  set i : Fin 3 := if t.1.1 ∈ M.2 then 2 else 0 with hi
  have hsm : seam M t = across M.1.val (if t.1.1 ∈ M.2 then 0 else 2) t := rfl
  obtain ⟨p, hp, hp'⟩ : ∃ p : Triangle, barycentric p i = 0 ∧ ∀ j, barycentric p j = 0 → j = i := by
    by_cases h : t.1.1 ∈ M.2
    · exact mid_two (hi.trans (ite_eq_left h))
    · exact mid_zero (hi.trans (ite_eq_right h))
  obtain ⟨p₁, h1⟩ := h (.inl ⟨p, hp, rfl⟩)
  obtain ⟨p₂, h2⟩ := h (.inr ⟨p, hp, rfl⟩)
  have e1 := half_flags (M := M) hp' h1.symm
  have e2 := half_flags (M := M) hp' h2.symm
  change t' = t ∨ t' = across M.1.val i t at e1
  change t' = seam M t ∨ t' = across M.1.val i (seam M t) at e2
  have b1 : (seam M t).2 = !t.2 := P70.seam_bit M t
  have hne : across M.1.val i t ≠ seam M t := by
    rw [hsm, hi]
    have hd := P73.edgeFlip_ne' t.1
    split_ifs <;> intro he <;> have := congrArg Prod.fst he <;> simp [across] at this
    · exact hd this.symm
    · exact hd this
  have hinv : across M.1.val i (seam M t) = t → False := fun he => hne (by
    have := congrArg (across M.1.val i) he
    rw [P70.across_involutive] at this; exact this.symm)
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · have h3 := congrArg Prod.snd (e1.symm.trans e2)
    rw [b1] at h3; revert h3; cases t.2 <;> simp
  · exact hinv (e2.symm.trans e1)
  · exact hne (e1.symm.trans e2)
  · have h3 := congrArg Prod.snd (e1.symm.trans e2)
    rw [P70.across_bit, P70.across_bit, b1] at h3
    revert h3; cases t.2 <;> simp

theorem side_rim (s : TutteSide M) : tutteSideTrace M s ⊆ rimPts M.1.val := by
  have key : ∀ (t : Flag n) (i : Fin 3), flagInclusion M.1.val t '' {p | barycentric p i = 0} ⊆ rimPts M.1.val := by
    rintro t i _ ⟨p, hp, rfl⟩
    exact ⟨t, p, fun h => (h i).ne' hp, rfl⟩
  rcases s with t | q
  · exact key t 1
  · exact union_subset (key _ _) (key _ _)
end Uncross

section Chart
variable {red : Bool} {z : PalmSample} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}
  {h : FlagSphere (representative J.sample.1).1.val → Sphere}

theorem place_injective (z : PalmSample) : Function.Injective (zPlace z) := P266.uniformization_injective _ _

theorem place_conformal (z : PalmSample) : IsConformalUniformization (zMap z).1.val (zPlace z) :=
  (P418.uniformization_spec (zMap z).1 z.2.1.1.2).1

/-- The chart on one flag is the uniformization on one flag. -/
theorem chart_flag (H : ChartFor red z y J h) (hJ : Coloured.ExactAt red J) {t} (ht : t ∈ (Coloured.interiorAt red J).flags) :
    ∃ t', ∀ p, h (flagInclusion _ t p) = zPlace z (flagInclusion (zMap z).1.val t' p) := by
  obtain ⟨a, ha⟩ := ((P1487.good (P1742.geo hJ)).flags_iff t).1 ht
  obtain ⟨q, -, e, -, -, -, -, h1, h2⟩ := H.disk
  cases hx : (cutSide red q).dart (e a) with
  | inl t' => exact ⟨t', h1 a t t' ha hx⟩
  | inr x =>
    obtain ⟨t', h3⟩ := H.flags t ht
    refine absurd ?_ (uncross (M := zMap z) x t')
    have h4 := h2 a
    rw [hx, ha] at h4
    refine (image_subset_image_iff (place_injective z)).1 ((h4.symm.subset.trans (image_mono ?_)).trans h3.subset)
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p, rfl⟩
end Chart

theorem coord_inj {b : Bool} {x y : Sphere} (hx : x ∈ sphereChartDomain b) (hy : y ∈ sphereChartDomain b)
    (h : sphereCoordinate b x = sphereCoordinate b y) : x = y := by
  have key : ∀ x ∈ sphereChartDomain b, ∀ y ∈ sphereChartDomain b, sphereCoordinate b x = sphereCoordinate b y → x = y := by
    intro x hx y hy h
    cases b
    · rw [← P30.pt_val (show x ≠ IGBlueprint.pole from hx), ← P30.pt_val (show y ≠ IGBlueprint.pole from hy)]
      exact congrArg _ h
    · rw [P266.coordinate_true', P266.coordinate_true'] at h
      have hp : ∀ w ∈ sphereChartDomain true, IGBlueprint.invert w ≠ IGBlueprint.pole := by
        intro w hw
        induction w using OnePoint.rec with
        | infty => exact OnePoint.coe_ne_infty _
        | coe w =>
          have hw0 : w ≠ 0 := fun h0 => hw (by rw [h0]; rfl)
          change (if w = 0 then IGBlueprint.pole else IGBlueprint.pt w⁻¹) ≠ _
          rw [ite_eq_right hw0]; exact OnePoint.coe_ne_infty _
      have h1 := (P30.pt_val (hp x hx)).symm.trans ((congrArg IGBlueprint.pt h).trans (P30.pt_val (hp y hy)))
      have := congrArg IGBlueprint.invert h1
      rwa [IGBlueprint.Lib.SphereTopology.invert_invert, IGBlueprint.Lib.SphereTopology.invert_invert] at this
  exact key x hx y hy h

end CriticalFK.P2009
#print axioms CriticalFK.P2009.uncross
#print axioms CriticalFK.P2009.chart_flag
#print axioms CriticalFK.P2009.coord_inj
