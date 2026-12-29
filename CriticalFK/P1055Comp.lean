import CriticalFK.P1055Arcs
import CriticalFK.P612Pull
import CriticalFK.P612DiskBoundary
import CriticalFK.P613Band
import CriticalFK.P613LoopPush
import CriticalFK.P613RimFields
import CriticalFK.P613FieldTransport

/-! P1055, part 7: the map between two half-planes outside two loops whose outsides are equal: composition of the two ring charts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 ST3 P612 P613
open S41 (closedH)

/-- A loop around the mark `w`, its closed inside `K` in the half-plane, and the ring chart `a` of its outside. -/
structure Holed (K : Set ℂ) (w : ℂ) (L : Loop) (z : ℂ) (a : ℂ → ℂ) (q : ℂ) : Prop where
  compact : IsCompact K
  up : K ⊆ H
  mark : w ∈ interior K
  simple : L.IsSimple
  sub : L.trace ⊆ pt '' points pWin
  around : S08.surroundsZero L
  edge : rootH w '' flat L.trace = frontier K
  full : P615.FullChart ‖q‖ (outside pWin L) (flat L.trace) z a
  inj : InjOn a (P615.cring ‖q‖)
  root : a q = 1

variable {K K' : Set ℂ} {w w' z z' q : ℂ} {L L' : Loop} {a b : ℂ → ℂ}

theorem Holed.mem (A : Holed K w L z a q) : w ∈ H := A.up (interior_subset A.mark)

theorem diskOutside_eq (A : Holed K w L z a q) : diskOutside L = outside pWin L ∪ sphere (0 : ℂ) 1 := by
  apply Subset.antisymm
  · rintro u ⟨hu, ho⟩
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h | h
    · refine Or.inl ⟨?_, ho⟩
      rw [P615.points_ringWin]
      refine ⟨norm_pos_iff.2 ?_, h⟩
      rintro rfl
      exact A.around (Or.inr ho)
    · exact Or.inr (mem_sphere_zero_iff_norm.2 h)
  · exact union_subset (outside_sub_diskOutside L) (circle_outside A.simple A.sub)

/-- The ring with its lower circle. -/
def low (q : ℂ) : Set ℂ := ring ‖q‖ ∪ sphere (0 : ℂ) ‖q‖
theorem low_sub (A : Holed K w L z a q) : low q ⊆ P615.cring ‖q‖ := by
  rintro u (h | h)
  · exact ⟨h.1.le, h.2.le⟩
  · have := mem_sphere_zero_iff_norm.1 h
    exact ⟨this.ge, this.le.trans A.full.radius.2.le⟩
theorem low_image (A : Holed K w L z a q) : a '' low q = diskOutside L := by
  rw [low, image_union, A.full.image, A.full.low.image_eq, diskOutside_eq A]

theorem T_bij (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) : BijOn (annularChange ‖q‖ a b) (diskOutside L) (diskOutside L') := by
  have h := annularChange_image (b := b) A.inj (low_sub A)
  rw [low_image A, low_image B] at h
  refine ⟨fun u hu => h ▸ mem_image_of_mem _ hu, (annularChange_inj A.inj B.inj).mono ?_, h.superset⟩
  rw [← low_image A]; exact image_mono (low_sub A)

theorem T_cont (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) : ContinuousOn (annularChange ‖q‖ a b) (diskOutside L ∪ flat L.trace) := by
  refine (annularChange_cont A.full.full B.full.full A.inj).mono (union_subset ?_ ?_)
  · rw [← low_image A]; exact image_mono (low_sub A)
  · rw [← A.full.edge]
    exact image_mono fun u hu => ⟨(show ‖u‖ = 1 from hu) ▸ A.full.radius.2.le, (show ‖u‖ = 1 from hu).le⟩

theorem T_back (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) : LeftInvOn (annularChange ‖q‖ b a) (annularChange ‖q‖ a b) (diskOutside L) := by
  rw [← low_image A]
  rintro _ ⟨u, hu, rfl⟩
  rw [annularChange_apply A.inj (low_sub A hu), annularChange_apply B.inj (low_sub A hu)]

/-- The map of the sphere charts. -/
def S (w w' : ℂ) (hw : w ∈ H) (hw' : w' ∈ H) (T : ℂ → ℂ) : SphereMap := rootChart w' hw' ∘ atInfinity T ∘ diskChart w hw

theorem disk_to (A : Holed K w L z a q) : BijOn (diskChart w A.mem) (closure half \ pt '' K) (pt '' diskOutside L) := by
  have he := rootChart_outside A.compact A.up A.mark A.simple A.sub A.around A.edge
  have hb := (rootChart w A.mem).bijective.bijOn_preimage (t := closure half \ pt '' K)
  rw [he] at hb
  exact Set.BijOn.symm (f := rootChart w A.mem) (g := diskChart w A.mem)
    ⟨fun z _ => (rootChart w A.mem).apply_symm_apply z, fun z _ => (rootChart w A.mem).symm_apply_apply z⟩ hb

theorem root_from (A : Holed K w L z a q) : BijOn (rootChart w A.mem) (pt '' diskOutside L) (closure half \ pt '' K) := by
  rw [← rootChart_outside A.compact A.up A.mark A.simple A.sub A.around A.edge]
  exact (rootChart w A.mem).bijective.bijOn_preimage

theorem lift_bij {f : ℂ → ℂ} {X Y : Set ℂ} (h : BijOn f X Y) : BijOn (atInfinity f) (pt '' X) (pt '' Y) := by
  refine ⟨?_, atInfinity_injOn h.injOn, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨f u, h.mapsTo hu, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h.surjOn hv
    exact ⟨pt u, mem_image_of_mem pt hu, rfl⟩

theorem lift_cont {f : ℂ → ℂ} {X : Set ℂ} (h : ContinuousOn f X) : ContinuousOn (atInfinity f) (pt '' X) := by
  rintro _ ⟨u, hu, rfl⟩
  have h1 : Tendsto (fun v => pt (f v)) (𝓝[X] u) (𝓝 (pt (f u))) := (OnePoint.continuous_coe.tendsto _).comp (h u hu)
  have h2 : 𝓝[pt '' X] (pt u) = map pt (𝓝[X] u) := (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq X u).symm
  show Tendsto _ (𝓝[pt '' X] (pt u)) _
  rw [h2, tendsto_map'_iff]
  exact h1

theorem S_bij (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) :
    BijOn (S w w' A.mem B.mem (annularChange ‖q‖ a b)) (closure half \ pt '' K) (closure half \ pt '' K') :=
  (root_from B).comp ((lift_bij (T_bij A B)).comp (disk_to A))

theorem S_cont (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) :
    ContinuousOn (S w w' A.mem B.mem (annularChange ‖q‖ a b)) (closure half \ pt '' K) :=
  (rootChart w' B.mem).continuous.comp_continuousOn
    ((lift_cont ((T_cont A B).mono subset_union_left)).comp (diskChart w A.mem).continuous.continuousOn (disk_to A).mapsTo)

theorem S_back (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) :
    LeftInvOn (S w' w B.mem A.mem (annularChange ‖q‖ b a)) (S w w' A.mem B.mem (annularChange ‖q‖ a b)) (closure half \ pt '' K) := by
  intro x hx
  obtain ⟨u, hu, he⟩ := (disk_to A).mapsTo hx
  show rootChart w A.mem (atInfinity _ (diskChart w' B.mem (rootChart w' B.mem (atInfinity _ (diskChart w A.mem x))))) = x
  rw [← he]
  have h1 : diskChart w' B.mem (rootChart w' B.mem (atInfinity (annularChange ‖q‖ a b) (pt u))) = pt (annularChange ‖q‖ a b u) :=
    (diskChart w' B.mem).apply_symm_apply _
  rw [h1]
  show rootChart w A.mem (pt (annularChange ‖q‖ b a (annularChange ‖q‖ a b u))) = x
  rw [T_back A B hu, he]
  exact (diskChart w A.mem).symm_apply_apply x

/-- The infinite point is fixed when its images on the circles correspond. -/
theorem S_pole (hw : w ∈ H) (hw' : w' ∈ H) {T : ℂ → ℂ} (hT : T (rootPhase w) = rootPhase w') : S w w' hw hw' T pole = pole := by
  show rootChart w' hw' (atInfinity T (diskChart w hw pole)) = pole
  have h1 : diskChart w hw pole = pt (rootPhase w) := Lib.N34_5Fin.rmob_pole hw _
  have h2 : diskChart w' hw' pole = pt (rootPhase w') := Lib.N34_5Fin.rmob_pole hw' _
  rw [h1]
  show rootChart w' hw' (pt (T (rootPhase w))) = pole
  rw [hT, ← h2]
  exact (diskChart w' hw').symm_apply_apply _

/-- The formula in the open half-plane. -/
theorem S_open (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) {x : ℂ} (hx : x ∈ H \ K) :
    P1007.diskCoord w x ∈ outside pWin L ∧ annularChange ‖q‖ a b (P1007.diskCoord w x) ∈ outside pWin L' ∧
    localCoord (S w w' A.mem B.mem (annularChange ‖q‖ a b)) x = rootH w' (annularChange ‖q‖ a b (P1007.diskCoord w x)) := by
  have h1 : P1007.diskCoord w x ∈ outside pWin L := by
    have h2 : pt x ∈ closure half \ pt '' K := ⟨subset_closure (mem_image_of_mem pt hx.1), by rw [pt_mem_image]; exact hx.2⟩
    obtain ⟨u, hu, he⟩ := (disk_to A).mapsTo h2
    rw [P1007.diskChart_pt A.mem hx.1] at he
    rw [OnePoint.coe_injective he, diskOutside_eq A] at hu
    exact hu.resolve_right fun h =>
      (P1007.mem_disk.1 (P1007.diskCoord_mem A.mem hx.1)).ne (mem_sphere_zero_iff_norm.1 h)
  have h4 : annularChange ‖q‖ a b (P1007.diskCoord w x) ∈ outside pWin L' := by
    have h := annularChange_image (b := b) A.inj (fun u hu => low_sub A (Or.inl hu) : ring ‖q‖ ⊆ _)
    rw [A.full.image, B.full.image] at h
    exact h ▸ mem_image_of_mem _ h1
  refine ⟨h1, h4, ?_⟩
  have h5 : ‖annularChange ‖q‖ a b (P1007.diskCoord w x)‖ < 1 := by
    have := h4.1; rw [P615.points_ringWin] at this; exact this.2
  show value (rootChart w' B.mem (atInfinity _ (diskChart w A.mem (pt x)))) = _
  rw [P1007.diskChart_pt A.mem hx.1]
  show value (rootChart w' B.mem (pt (annularChange ‖q‖ a b (P1007.diskCoord w x)))) = _
  rw [rootChart_pt B.mem h5]; rfl

end CriticalFK.P1055
#print axioms CriticalFK.P1055.S_open
