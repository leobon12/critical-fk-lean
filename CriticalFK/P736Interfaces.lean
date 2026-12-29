import CriticalFK.P221Plan
import CriticalFK.P221PunctRim

/-! Interfaces for transporting the finite composition tree through a puncture. -/
noncomputable section
open Set Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P736
open S10 P211

/-- Equality of finite-coordinate traces in an ambient chart. -/
def LayerMatch (U : Window) (g : ℂ → ℂ) (A B : Layer) : Prop :=
  ∀ w ∈ points U, w ∈ B.trace ↔ g w ∈ A.trace

/-- The parts of a node needed by the two finite composition identities.
The first node is in the bounded source; the second is in the image. -/
structure NodeMatch (U : Window) (g : ℂ → ℂ) (N M : HalfNode) : Prop where
  mean : N.mean = M.mean
  inside : M.domain ≤ U
  half_bounds : P221.TraceBounds M.domain (HL M)
  full_bounds : P221.TraceBounds M.domain (FF M)
  asym_bounds : ∀ b, P221.TraceBounds M.domain (AL M (sg b))
  half : LayerMatch U g (HL N) (HL M)
  full : LayerMatch U g (FF N) (FF M)
  asym : ∀ b, LayerMatch U g (AL N (sg b)) (AL M (sg b))

/-- Matching is by actual component indices, without any stopping rule. -/
def TreeMatch (U : Window) (g : ℂ → ℂ) : ℕ → HalfNode → HalfNode → Prop
  | 0, N, M => NodeMatch U g N M
  | n + 1, N, M => NodeMatch U g N M ∧
      (∀ i, CellIndex N.domain (HL N) i →
        ∃ j, CellIndex M.domain (HL M) j ∧ TreeMatch U g n (ch N i) (ch M j)) ∧
      (∀ j, CellIndex M.domain (HL M) j →
        ∃ i, CellIndex N.domain (HL N) i ∧ TreeMatch U g n (ch N i) (ch M j))

/-- Covariance in a fixed pair of subwindows of a puncture chart. The
restriction identity lets this interface be applied inside conditional laws;
no measurable choice of a new conformal chart is required. -/
def SubwindowCovariance : Prop :=
  ∀ (D U : Window) (q : ℂ) (f g : ℂ → ℂ) (P : P201.Punct D U q f g),
  ∀ (V W : Window), V ≤ D → W ≤ U → IsDirichletDomain V →
    IsDirichletDomain W → q ∉ frontier (points V) →
    (∀ w ∈ points U, w ∈ points W ↔ g w ∈ points V) →
  ∀ (c a b : ℝ), 0 < a → 0 < b → 2 * heightGap ≤ a + b →
    ∃ T : Fld V → Fld W, Measurable T ∧
      (gffLaw V (fun _ => c)).map T = gffLaw W (fun _ => c) ∧
      (∀ k : Fld D, restrictField W (P201.rf P k) = T (restrictField V k)) ∧
      ∀ᵐ k ∂gffLaw V (fun _ => c),
        LayerMatch U g (twoValued V c a b k) (twoValued W c a b (T k)) ∧
        ∀ w ∈ points W,
          layerMean W (twoValued W c a b (T k)) w =
            layerMean V (twoValued V c a b k) (g w)

end CriticalFK.P736
