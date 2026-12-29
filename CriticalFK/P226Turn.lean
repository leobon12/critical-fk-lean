import CriticalFK.P226Continue
import CriticalFK.S11DefsPathData
import IGBlueprint.Lib.N13_1FinUniq

/-!
# P226: from the matching clause to the equality of the portions

`Fol f φ`: the chart `f` is `φ` after a dilation. `turn_of`: the last clause of `MatchingInside` gives the side of the first common contact.
`matched_eq`, `matched_grow`: P6.13 and the strict extension for two ridden paths, without probability.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample later)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open QuantumZipper (Hbar)

variable {C : Set Sample} {φ ψ f g : SphereMap} {R S : Set Sph} {V : Window} {X Y : Stage} {gA gB : HField} {F : ℕ → Set Sph} {p q : Curve}
  {κ ν : ℝ → ℝ≥0} {s t τ u σ v : ℝ}

/-- The chart `f` is the chart `φ` after a dilation. -/
def Fol (f φ : SphereMap) : Prop := ∃ a : ℝ, 0 < a ∧ EqOn f (φ ∘ N17_2Chart.aff a 0) (closure half)

theorem fol_refl (φ : SphereMap) : Fol φ φ := ⟨1, one_pos, fun z _ => by
  have h : N17_2Chart.aff 1 0 z = z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => show pt _ = pt _; simp
  show φ z = φ (N17_2Chart.aff 1 0 z)
  rw [h]⟩

/-- The side which the chart `f` reads at a real point of `φ`. -/
theorem Fol.side (hf : Fol f φ) (h : Cht φ R) (x : ℝ) : 0 < (value (InverseOn f (closure half) (φ (pt x)))).re ↔ 0 < x := by
  obtain ⟨a, ha, he⟩ := hf
  have hb : ∀ y : ℝ, pt (y : ℂ) ∈ closure half := fun y => N27_4Fin.pt_bar (real_mem y)
  have hw : pt ((x / a : ℝ) : ℂ) ∈ closure half ∧ f (pt ((x / a : ℝ) : ℂ)) = φ (pt x) := by
    refine ⟨hb _, (he (hb _)).trans ?_⟩
    show φ (pt ((a : ℂ) * ((x / a : ℝ) : ℂ) + ((0 : ℝ) : ℂ))) = _
    congr 2
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    push_cast
    rw [add_zero, mul_div_cancel₀ _ ha']
  obtain ⟨h1, h2⟩ := Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ f z = φ (pt x)) ⟨_, hw⟩
  change InverseOn f (closure half) (φ (pt x)) ∈ closure half at h1
  change f (InverseOn f (closure half) (φ (pt x))) = φ (pt x) at h2
  generalize InverseOn f (closure half) (φ (pt x)) = w at h1 h2
  rw [he h1] at h2
  have hm : N17_2Chart.aff a 0 w ∈ closure half := by
    induction w using OnePoint.rec with
    | infty => exact h1
    | coe z =>
      refine N27_4Fin.pt_bar ?_
      have h3 : (0 : ℝ) ≤ z.im := N1_1.mem_closure_half h1
      show (0 : ℝ) ≤ ((a : ℂ) * z + ((0 : ℝ) : ℂ)).im
      simpa using mul_nonneg ha.le h3
  have h4 := h.inj hm (hb x) h2
  induction w using OnePoint.rec with
  | infty => exact absurd h4.symm (OnePoint.coe_ne_infty _)
  | coe z =>
    have h5 : (a : ℂ) * z + ((0 : ℝ) : ℂ) = x := OnePoint.coe_injective h4
    have h6 : a * z.re = x := by simpa using congrArg Complex.re h5
    show 0 < z.re ↔ 0 < x
    rw [← h6]
    exact (mul_pos_iff_of_pos_left ha).symm

theorem Ridden.front (A : Ridden C φ X gA F p κ) (h : Cht φ R) (h0 : 0 ≤ t) (h1 : t < 1) (hR : p.run t ∉ R) : p.run t ∈ frontier R := by
  rw [h.unif.2.1.1.frontier_eq]
  refine ⟨?_, hR⟩
  rw [← h.image, A.run h0 h1]
  exact mem_image_of_mem _ (eta_mem A _).2

theorem Ridden.zero_not (A : Ridden C φ X gA F p κ) (h : Cht φ R) : p.run 0 ∉ R := by
  rw [A.run le_rfl one_pos, A.clk.zero, A.test.reg.gen.1.1, h.mem_iff (N27_4Fin.pt_bar (show (0 : ℝ) ≤ (0 : ℂ).im by simp)), pt_half]
  exact fun h2 => lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < (0 : ℂ).im from h2))

/-- The first contact is the first time off the region. -/
theorem first_eq (hR : IsOpen R) (hτ : τ ∈ Ioo s t) (hf : p.run τ ∈ frontier R) (hin : ∀ r ∈ Ico s τ, p.run r ∈ R) :
    sInf (insert t {u | u ∈ Ioc s t ∧ p.run u ∈ frontier R}) = τ := by
  refine IsLeast.csInf_eq ⟨Or.inr ⟨⟨hτ.1, hτ.2.le⟩, hf⟩, ?_⟩
  rintro r (rfl | ⟨hr, hr'⟩)
  · exact hτ.2.le
  · by_contra hn
    rw [hR.frontier_eq] at hr'
    exact hr'.2 (hin r ⟨hr.1.le, not_le.1 hn⟩)

/-- **The side of the first common contact.** -/
theorem turn_of (h : Two φ ψ R S (onSphere V)) (A : Ridden C φ X gA F p κ) (B : Ridden C ψ Y gB F q ν) (hf : Fol f φ) (hg : Fol g ψ)
    (hm : S11.MatchingInside R S V f g p q s t u v) : Turn R X Y κ ν p q s t u v := by
  obtain ⟨s0, st, t1, u0, uv, v1, hV, hV', -, -, hd⟩ := hm
  intro τ hτ σ hσ he hR hin hin'
  have hτ0 : 0 < τ := s0.trans_lt hτ.1
  have hσ0 : 0 < σ := u0.trans_lt hσ.1
  have hτ1 : τ < 1 := hτ.2.trans_le t1
  have hσ1 : σ < 1 := hσ.2.trans_le v1
  have mV : ∀ r ∈ Icc u v, q.run r ∈ onSphere V := fun r hr => hV'.1 (by rw [N47_3Fin.trace_part q u0 uv.le v1]; exact mem_image_of_mem _ hr)
  have hS : q.run σ ∉ S := by rw [← h.reg (mV σ ⟨hσ.1.le, hσ.2.le⟩), ← he]; exact hR
  have hinS : ∀ r ∈ Ico u σ, q.run r ∈ S := fun r hr => (h.reg (mV r ⟨hr.1, (hr.2.trans hσ.2).le⟩)).1 (hin' r hr)
  have a1 := A.real_pt h.A hτ0.le hτ1 hR
  have b1 := B.real_pt h.B hσ0.le hσ1 hS
  have fA := A.front h.A hτ0.le hτ1 hR
  have fB := B.front h.B hσ0.le hσ1 hS
  have e1 : 0 < (value (InverseOn f (closure half) (p.run τ))).re ↔ 0 < (X.η (κ τ)).re := by
    rw [A.run hτ0.le hτ1, a1]; exact hf.side h.A _
  have e2 : 0 < (value (InverseOn g (closure half) (q.run σ))).re ↔ 0 < (Y.η (ν σ)).re := by
    rw [B.run hσ0.le hσ1, b1]; exact hg.side h.B _
  rw [← e1, ← e2]
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -, h1⟩ | h1
  · exact absurd (hin 0 ⟨le_rfl, hτ0⟩) (A.zero_not h.A)
  · have h2 := h1 (p.run τ) fA (by rw [N47_3Fin.trace_part p s0 st.le le_rfl]; exact mem_image_of_mem _ ⟨hτ.1.le, hτ.2.le⟩)
      (by rw [he, N47_3Fin.trace_part q u0 uv.le le_rfl]; exact mem_image_of_mem _ ⟨hσ.1.le, hσ.2.le⟩)
      (fun h3 => hτ0.ne' (A.simple ⟨hτ0.le, hτ1.le⟩ ⟨le_rfl, zero_le_one⟩ h3))
      (fun h3 => hσ0.ne' (B.simple ⟨hσ0.le, hσ1.le⟩ ⟨le_rfl, zero_le_one⟩ (he.symm.trans h3)))
    rw [h2, he]
  · unfold S11.firstDirectionIn at h1
    rw [ite_eq_left ⟨τ, ⟨hτ.1, hτ.2.le⟩, fA⟩, ite_eq_left ⟨σ, ⟨hσ.1, hσ.2.le⟩, fB⟩, first_eq h.A.unif.2.1.1 hτ fA hin,
      first_eq h.B.unif.2.1.1 hσ fB hinS] at h1
    exact decide_eq_decide.1 (Option.some.inj h1)

theorem inside_end (hm : S11.MatchingInside R S V f g p q s t u v) : p.run t = q.run v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h | ⟨rfl, rfl, h⟩, -⟩ := hm
  · have h1 := commonTerminal_finish h
    rwa [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at h1
  · exact h

theorem inside_images (hm : S11.MatchingInside R S V f g p q s t u v) :
    p.run '' Icc s t ⊆ onSphere V ∧ q.run '' Icc u v ⊆ onSphere V := by
  obtain ⟨s0, st, t1, u0, uv, v1, h, h', -⟩ := hm
  exact ⟨by rw [← N47_3Fin.trace_part p s0 st.le t1]; exact h.1, by rw [← N47_3Fin.trace_part q u0 uv.le v1]; exact h'.1⟩

variable {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ _ : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}

/-- **P6.13 for two ridden paths.** -/
theorem matched_eq (hF : Fam F) (hC : Loaded 4 C G Q E) (h : Two φ ψ R S (onSphere V)) (hs : SameFld φ ψ (onSphere V) gA gB)
    (A : Ridden C φ X gA F p κ) (B : Ridden C ψ Y gB F q ν) (hf : Fol f φ) (hg : Fol g ψ)
    (hm : S11.MatchingInside R S V f g p q s t u v) : p.part s t = q.part u v :=
  portions_eq hF hC h hs A B hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 (inside_end hm) (inside_images hm).1 (inside_images hm).2
    (turn_of h A B hf hg hm) hm.2.2.2.2.2.2.2.2.1

/-- **The strict extension for two ridden paths.** -/
theorem matched_grow (hF : Fam F) (hC : Loaded 4 C G Q E) (h : Two φ ψ R S (onSphere V)) (hs : SameFld φ ψ (onSphere V) gA gB)
    (A : Ridden C φ X gA F p κ) (B : Ridden C ψ Y gB F q ν) (hf : Fol f φ) (hg : Fol g ψ)
    (hm : S11.MatchingInside R S V f g p q s t u v) (a : Curve) (ha : a.Nontrivial) (hap : a.Prefix (p.part s t)) (haq : a.Prefix (q.part u v))
    (np : a ≠ p.part s t) (nq : a ≠ q.part u v) : ∃ b : Curve, a.StrictPrefix b ∧ b.Prefix (p.part s t) ∧ b.Prefix (q.part u v) :=
  grow hF hC h hs A B hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 (inside_end hm) (inside_images hm).1 (inside_images hm).2
    (turn_of h A B hf hg hm) a ha hap haq np nq

end CriticalFK.P226
