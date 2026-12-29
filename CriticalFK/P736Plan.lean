import CriticalFK.P736Root

/-! Finite, independent interfaces for P221's exterior Gaussian composition. -/
noncomputable section
open Set Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P736
open S10 P211

/-- Restrict the ambient chart and use P201.gv_punct and greenCov_subdomain_transport
for the field law and restriction identity. For layer covariance use P201.tr,
P201.meas_tr, P201.tr_conn, P201.coup_of, and P201.maps_agree.
The puncture is either interior or outside the closure; point_null handles
the interior case. No random subwindow or composition identity occurs here. -/
def Gap1 : Prop := SubwindowCovariance

/-- Use P212.ae_cells/down/up (P212Fibre.lean) to freeze each half-layer and its
component fields, with the supplied restriction identity. Match components
using P201.conn_punct and ix_conn; read labels with tr_mean. The countable
indices give simultaneous a.e. matches. Use P736.root_node_match_ae at the root;
point_null keeps the puncture off each exposed half-layer and cell frontier. -/
def Gap2 : Prop := SubwindowCovariance →
  ∀ (D U : Window) (q : ℂ) (f g : ℂ → ℂ) (P : P201.Punct D U q f g),
    IsDirichletDomain U → ∀ m : ℝ, ∀ E : Fld U → Fld D, Measurable E →
    (∀ᵐ k ∂gffLaw D (fun _ => m * heightGap), E (P201.rf P k) = k) →
    ∀ᵐ h ∂gffLaw U (fun _ => m * heightGap),
      TreeMatch U g 2 (rootNode D m (E h)) (rootNode U m h)

/-- Turn Comp2 and Sel into equalities with closures of their trace unions, using
P221.sub_closed_iff_basis and P211.closure_hit. Match those unions with
TreeMatch's two directions, then transport relative closure through the
punctured chart. At the outer frontier use the root half-layer's TraceBounds;
never identify planar closure across the pole. -/
def Gap3 : Prop :=
  ∀ (D U : Window) (q : ℂ) (f g : ℂ → ℂ) (_P : P201.Punct D U q f g),
  ∀ (m : ℝ) (k : Fld D) (h : Fld U),
    TreeMatch U g 2 (rootNode D m k) (rootNode U m h) →
    Comp2 (rootNode D m k) → Sel (rootNode D m k) →
    Comp2 (rootNode U m h) ∧ Sel (rootNode U m h)

theorem Gap3_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CriticalFK.P221.Gap3 := by
  intro U hU m
  rcases hU with hb | he
  · filter_upwards [P221.Bounded.ae_comp (Or.inl hb) hb.2 m,
      P221.Bounded.ae_sel (Or.inl hb) hb.2 m] with h hc hs using ⟨hc, hs⟩
  · obtain ⟨D, q, f, g, P⟩ := P201.exists_punct he
    obtain ⟨E, hE, hEk⟩ := P201.exists_inv P (m * heightGap)
    filter_upwards [h2 h1 D U q f g P (Or.inr he) m E hE hEk,
      P201.pull_ae P (Or.inr he) hE hEk
        (P221.Bounded.ae_comp (Or.inl P.dir) P.dir.2 m),
      P201.pull_ae P (Or.inr he) hE hEk
        (P221.Bounded.ae_sel (Or.inl P.dir) P.dir.2 m)] with h ht hc hs
    exact h3 D U q f g P m (E h) h ht hc hs

end CriticalFK.P736
