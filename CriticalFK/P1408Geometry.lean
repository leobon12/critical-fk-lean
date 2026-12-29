import CriticalFK.P46Internal
import CriticalFK.S18DefsData

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1408

abbrev DomainCode := Finset P02.RationalDisk

def domain (O : Window) (F : DomainCode) : Set O :=
  {x | ∃ r ∈ F, x.val ∈ (P02.diskWindow r : Set ℂ)}

def compactDomain (O : Window) (F : DomainCode) : Set O :=
  {x | ∃ r ∈ F, x.val ∈ Metric.closedBall (P02.diskCenter r) (r.2.2 : ℝ)}

theorem domain_open (O : Window) (F : DomainCode) : IsOpen (domain O F) := by
  have he : domain O F = ⋃ r ∈ F,
      (Subtype.val ⁻¹' (P02.diskWindow r : Set ℂ)) := by ext; simp [domain]
  rw [he]
  exact isOpen_biUnion fun r _ => (P02.diskWindow r).isOpen.preimage continuous_subtype_val

theorem compactDomain_closed (O : Window) (F : DomainCode) :
    IsClosed (compactDomain O F) := by
  have he : compactDomain O F = ⋃ r ∈ F,
      (Subtype.val ⁻¹' Metric.closedBall (P02.diskCenter r) (r.2.2 : ℝ)) := by
    ext; simp [compactDomain]
  rw [he]
  exact F.finite_toSet.isClosed_biUnion fun r _ =>
    Metric.isClosed_closedBall.preimage continuous_subtype_val

theorem domain_sub (O : Window) (F : DomainCode) : domain O F ⊆ compactDomain O F := by
  rintro x ⟨r, hr, hx⟩
  exact ⟨r, hr, Metric.ball_subset_closedBall hx⟩

theorem closure_domain_sub (O : Window) (F : DomainCode) :
    closure (domain O F) ⊆ compactDomain O F :=
  closure_minimal (domain_sub O F) (compactDomain_closed O F)

/-- Rational disks are chosen in the ambient image of the open subset of the chart.
Their closed disks therefore avoid every point omitted from the chart. -/
theorem rational_neighborhood {O : Window} {K V : Set O}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ F : DomainCode, K ⊆ domain O F ∧ compactDomain O F ⊆ V ∧
      IsCompact (compactDomain O F) := by
  have hopen : IsOpen (Subtype.val '' V : Set ℂ) := O.isOpen.isOpenMap_subtype_val _ hV
  have hloc : ∀ x ∈ K, ∃ r : P02.RationalDisk,
      x.val ∈ (P02.diskWindow r : Set ℂ) ∧
      Metric.closedBall (P02.diskCenter r) (r.2.2 : ℝ) ⊆ Subtype.val '' V := by
    intro x hx
    obtain ⟨r, -, hxr, hr⟩ := P46.exists_rational_disk hopen (mem_image_of_mem _ (hKV hx))
    exact ⟨r, hxr, hr⟩
  let R := {r : P02.RationalDisk |
    Metric.closedBall (P02.diskCenter r) (r.2.2 : ℝ) ⊆ Subtype.val '' V}
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover
    (fun r : R => (Subtype.val ⁻¹' (P02.diskWindow r.val : Set ℂ)))
    (fun r => (P02.diskWindow r.val).isOpen.preimage continuous_subtype_val)
    (fun x hx => by obtain ⟨r, hx, hr⟩ := hloc x hx; exact mem_iUnion.2 ⟨⟨r, hr⟩, hx⟩)
  refine ⟨F.image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (hF hx)
    exact ⟨r.val, Finset.mem_image_of_mem _ hr, hxr⟩
  · rintro x ⟨r, hr, hx⟩
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨y, hy, he⟩ := r.property hx
    exact (Subtype.ext he : y = x) ▸ hy
  · have hc : ∀ r ∈ F.image Subtype.val,
        IsCompact (Subtype.val ⁻¹' Metric.closedBall (P02.diskCenter r) (r.2.2 : ℝ) : Set O) := by
      intro r hr
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hr
      apply Topology.IsInducing.subtypeVal.isCompact_preimage'
        (isCompact_closedBall _ _)
      exact r.property.trans (image_subset_range _ _)
    have he : compactDomain O (F.image Subtype.val) = ⋃ r ∈ F.image Subtype.val,
        (Subtype.val ⁻¹' Metric.closedBall (P02.diskCenter r) (r.2.2 : ℝ)) := by
      ext; simp [compactDomain]
    rw [he]
    exact (F.image Subtype.val).isCompact_biUnion hc

/-- Three nested rational domains; only their protection properties are retained. -/
def Geometry (O : Window) :=
  {g : DomainCode × DomainCode × DomainCode //
    IsCompact (closure (domain O g.1)) ∧
    closure (domain O g.1) ⊆ domain O g.2.1 ∧
    IsCompact (compactDomain O g.2.2) ∧ compactDomain O g.2.2 ⊆ domain O g.1}

instance (O : Window) : Countable (Geometry O) := inferInstanceAs (Countable (Subtype _))

def Geometry.U {O : Window} (g : Geometry O) := domain O g.val.1
def Geometry.W {O : Window} (g : Geometry O) := domain O g.val.2.1
def Geometry.K {O : Window} (g : Geometry O) := compactDomain O g.val.2.2

theorem nested_geometry {O : Window} {K U W : Set O}
    (hK : IsCompact K) (hU : IsOpen U) (hW : IsOpen W)
    (hKU : K ⊆ U) (hUW : U ⊆ W) :
    ∃ g : Geometry O, K ⊆ g.K ∧ g.U ⊆ U ∧ g.W ⊆ W := by
  obtain ⟨F, hKF, hFU, hFc⟩ := rational_neighborhood hK hU hKU
  obtain ⟨G, hFG, hGU, hGc⟩ := rational_neighborhood hFc hU hFU
  obtain ⟨H, hGH, hHW, hHc⟩ := rational_neighborhood hGc hW (hGU.trans hUW)
  refine ⟨⟨(G,H,F), ?_⟩, hKF.trans (domain_sub O F),
    (domain_sub O G).trans hGU, (domain_sub O H).trans hHW⟩
  exact ⟨hGc.of_isClosed_subset isClosed_closure (closure_domain_sub O G),
    (closure_domain_sub O G).trans hGH, hFc, hFG⟩

end CriticalFK.P1408
