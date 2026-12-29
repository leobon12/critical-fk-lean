import CriticalFK.P201Rough
import CriticalFK.P201Kon
import CriticalFK.P201Geom
import CriticalFK.P201AvoidMain
import CriticalFK.P201Disj
import CriticalFK.P25Det
import CriticalFK.P201New
import CriticalFK.P201Main
import CriticalFK.P201Given

/-! P201: **the boundaries of the cells of the layer with the heights `c ± 2λ` are disjoint simple loops**, for
every bounded domain; and `S43.U6_1a`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (shore)
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed
open S10

theorem vt0 : Xs.Vt ⟨.P, 0⟩ := Or.inl (Or.inr (Or.inl rfl))

/-- The tree of the layer. -/
def Tz : Tr := Ts Xs ⟨.P, 0⟩

theorem Tz_ok : Tz.Ok (max Xs.a Xs.b) := Ts_ok vt0

theorem Tz_typed : Typed Tz Xs (tyT Xs ⟨.P, 0⟩) 0 := Ts_typed vt0

/-- The set of the final nodes. -/
def Nz : Set Nd := Typed.Nf Xs (tyT Xs ⟨.P, 0⟩) 0

theorem Tz_rgn : Rgn Tz.P (2 * lm4) (2 * lm4) (Tz.rg Nz) (Tz.vf Nz) :=
  Tz_typed.rgn Tz_ok rfl (Ts_ni vt0)

/-- What holds for almost every sample. -/
theorem ae_picture {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hA : volume (φ '' H) ≠ ∞) :
    ∀ᵐ ω ∂Tz.P, (∀ ν, Tz.bd Nz ω ν → Tz.ch ν ω '' closure half ⊆ half) ∧ (∀ x y, ¬ Ct (Tz.rg Nz ω) x y) ∧
      ∀ r : ℝ, 0 < r → {ν | Tz.bd Nz ω ν ∧ ∃ z ∈ V (Tz.ch ν ω), ∃ z' ∈ V (Tz.ch ν ω),
        r ≤ ‖φ z - φ z'‖}.Finite := by
  obtain ⟨α, C, hE⟩ := exists_est
  have hP := Tz_ok.prob
  have hR := Tz_rgn
  have hR' : Rgn Tz.P (2 * lm4 + 0) (2 * lm4 - 0) (Tz.rg Nz) (Tz.vf Nz) := by
    rw [add_zero, sub_zero]; exact hR
  obtain ⟨s, hs, -⟩ := exists_dq I_mem_H
  have a1 : ∀ᵐ ω ∂Tz.P, ∀ i, ∀ σ : IGBlueprint.Side, ∀ e : Bool, ¬ Ev (Tz.rg Nz ω) (Tz.vf Nz ω) (s i)
      (if e then 2 * lm4 else -(2 * lm4)) (shore σ) :=
    ae_all_iff.2 fun i => by
      have h : ∀ σ : IGBlueprint.Side, ∀ᵐ ω ∂Tz.P, ∀ e : Bool, ¬ Ev (Tz.rg Nz ω) (Tz.vf Nz ω) (s i)
          (if e then 2 * lm4 else -(2 * lm4)) (shore σ) := fun σ => ae_all_iff.2 fun e => by
        rw [ae_iff]; simp only [not_not]
        exact avoid22 hR (hs.mem i) σ (by cases e <;> simp)
      filter_upwards [h .left, h .right] with ω h1 h2 σ e
      cases σ
      · exact h1 e
      · exact h2 e
  have a2 : ∀ᵐ ω ∂Tz.P, ∀ i j, ¬ Ct (Tz.rg Nz ω) (s i) (s j) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      rw [ae_iff]; simp only [not_not]
      exact ct_zero hR (hs.mem i) (hs.mem j)
  have a3 : ∀ᵐ ω ∂Tz.P, ∀ k : ℕ, hyp {z | Bad (Tz.rg Nz ω) φ (α / 4) (1 / ((k : ℝ) + 1)) z} < ∞ :=
    ae_all_iff.2 fun k => ae_bad hE (Or.inr (Or.inl rfl)) hR' hd hi hA (by positivity)
  have a4 := fin_large Tz_typed Tz_ok (Ts_ni vt0)
  filter_upwards [a1, a2, a3, a4] with ω h1 h2 h3 h4
  have hD : IsOpen (Tz.rg Nz ω) := hR.op ω
  have hDH : Tz.rg Nz ω ⊆ H := hR.sub ω
  refine ⟨fun ν hν => ?_, fun x y hxy => ?_, fun r hr => ?_⟩
  · have hG := Tz_ok.gd ν ω
    obtain ⟨i, hi⟩ := hs.dense _ hG.V_open hG.V_sub ⟨_, _, I_mem_H, rfl⟩
    have hiD : s i ∈ Tz.rg Nz ω := mem_iUnion.2 ⟨ν, mem_iUnion.2 ⟨hν, hi⟩⟩
    rintro _ ⟨p, hp, rfl⟩
    by_contra hno
    have hev : ∀ σ : IGBlueprint.Side, Tz.ch ν ω p ∉ shore σ := fun σ hσ => by
      have hmem : (closure (IGBlueprint.pt '' connectedComponentIn (Tz.rg Nz ω) (s i)) ∩ shore σ).Nonempty := by
        rw [cc_rg Tz_ok hν hi, closure_V hG]
        exact ⟨_, mem_image_of_mem _ hp, hσ⟩
      rcases hR.two ω _ hiD with e | e
      · exact h1 i σ false ⟨hiD, by rw [e]; rfl, hmem⟩
      · exact h1 i σ true ⟨hiD, by rw [e]; rfl, hmem⟩
    rcases half_cases (maps_cl hG hp) hno .left with h | h
    · exact hev _ h
    · exact hev _ h
  · obtain ⟨hx, hy, hne, hcl⟩ := hxy
    obtain ⟨i, hi⟩ := hs.dense _ (hD.connectedComponentIn (x := x))
      ((connectedComponentIn_subset _ _).trans hDH) ⟨x, mem_connectedComponentIn hx⟩
    obtain ⟨j, hj⟩ := hs.dense _ (hD.connectedComponentIn (x := y))
      ((connectedComponentIn_subset _ _).trans hDH) ⟨y, mem_connectedComponentIn hy⟩
    have ei := connectedComponentIn_eq hi
    have ej := connectedComponentIn_eq hj
    refine h2 i j ⟨connectedComponentIn_subset _ _ hi, connectedComponentIn_subset _ _ hj, ?_, ?_⟩
    · rw [← ei]
      intro h
      apply hne
      rw [connectedComponentIn_eq h, ← ej]
      exact mem_connectedComponentIn hy
    · rw [← ei, ← ej]; exact hcl
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    set S := {ν | Tz.bd Nz ω ν ∧ ∃ z ∈ V (Tz.ch ν ω), ∃ z' ∈ V (Tz.ch ν ω), r ≤ ‖φ z - φ z'‖} with hS
    have hex : ∀ ν, ∃ p : ℂ × ℂ, ν ∈ S → p.1 ∈ V (Tz.ch ν ω) ∧ p.2 ∈ V (Tz.ch ν ω) ∧ r ≤ ‖φ p.1 - φ p.2‖ := fun ν => by
      by_cases hν : ν ∈ S
      · obtain ⟨-, z, hz, z', hz', h⟩ := hν
        exact ⟨(z, z'), fun _ => ⟨hz, hz', h⟩⟩
      · exact ⟨(0, 0), fun h => absurd h hν⟩
    choose p hp using hex
    refine fin_rough (D := Tz.rg Nz ω) (u := fun ν => (p ν).1) (u' := fun ν => (p ν).2) hd hi
      (by linarith [hE.pos] : 0 < α / 4) (by linarith [hE.le]) hk0 hDH (h3 k) (fun ν hν => ?_) fun δ hδ => ?_
    · obtain ⟨q1, q2, q3⟩ := hp ν hν
      refine ⟨mem_iUnion.2 ⟨ν, mem_iUnion.2 ⟨hν.1, q1⟩⟩, ?_, hk.le.trans q3⟩
      rw [cc_rg Tz_ok hν.1 q1]; exact q2
    · refine (h4 δ hδ).subset ?_
      rintro ν ⟨hν, h⟩
      obtain ⟨q1, q2, q3⟩ := hp ν hν
      exact ⟨hν.1, _, q1, _, q2, h⟩

/-- The layer of a bounded domain is good. -/
theorem layer_good {U : Window} (hU : BoundedDisk U) (c : ℝ) {F : Fld U → Layer}
    (hF : TwoValuedMap U c (2 * lm4) (2 * lm4) F) : ∀ᵐ h ∂gffLaw U (fun _ => c),
      GoodJ U (F h) ∧ ∀ n, CellIndex U (F h) n → JordanDisk (onSphere (cell U (F h) n)) := by
  have hl := lm4_pos
  have hP := Tz_ok.prob
  obtain ⟨φ, hφ⟩ := exists_chart hU
  have hA : volume (φ '' H) ≠ ∞ := by
    rw [show φ '' H = points U from hφ.2.image_eq]
    exact hU.2.measure_lt_top.ne
  refine Rgn.transfer hφ hU Tz_rgn (by linarith) (by linarith) (show 2 * lm4 ≤ 2 * lm4 + 2 * lm4 by linarith) c hF
    (p := fun A => GoodJ U A ∧ ∀ n, CellIndex U A n → JordanDisk (onSphere (cell U A n)))
    (fun A A' h _ hg => ⟨hg.1.congr h, fun n hn => cell_congr' h n ▸ hg.2 n ((index_congr h n).2 hn)⟩) ?_
  filter_upwards [ae_picture hφ.1 hφ.2.injOn hA] with ω ⟨h1, h2, h3⟩
  refine goodJ_mk hφ (Tz_rgn.op ω) (Tz_rgn.sub ω) (fun x hx => ?_) h2 fun r hr => ?_
  · obtain ⟨ν, hν⟩ := mem_iUnion.1 hx
    obtain ⟨hν, hxν⟩ := mem_iUnion.1 hν
    exact ⟨_, Tz_ok.gd ν ω, cc_rg Tz_ok hν hxν, h1 ν hν⟩
  · refine ((h3 r hr).image fun ν => V (Tz.ch ν ω)).subset ?_
    rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    obtain ⟨ν, hν⟩ := mem_iUnion.1 hx
    obtain ⟨hν, hxν⟩ := mem_iUnion.1 hν
    have e := cc_rg Tz_ok hν hxν
    rw [e] at h
    exact ⟨ν, ⟨hν, h⟩, e.symm⟩

/-- **The loops of the layer.** -/
theorem layerIsLoops {U : Window} (hU : BoundedDisk U) (c : ℝ) : S43.LayerIsLoops U c := by
  have hl := lm4_pos
  have hF : TwoValuedMap U c (2 * lm4) (2 * lm4) (twoValued U c (2 * lm4) (2 * lm4)) :=
    fam_map existsTwoValued (Or.inl hU) ⟨by linarith, by linarith, show 2 * lm4 ≤ 2 * lm4 + 2 * lm4 by linarith⟩
  have h1 := (layer_good hU c hF).mono fun _ h => h.1
  have hm : Measurable (twoValued U c (2 * lm4) (2 * lm4)) := hF.1
  have h2 : ∀ᵐ A ∂(gffLaw U fun _ => c).map (twoValued U c (2 * lm4) (2 * lm4)), GoodJ U A := by
    have hP : IsProbabilityMeasure (gffLaw U fun _ => c) := gff_prob hU.2 c
    rw [ae_iff] at h1 ⊢
    have hn := (null_goodJ hU.2 ((gffLaw U fun _ => c).map (twoValued U c (2 * lm4) (2 * lm4)))).compl
    exact (Measure.map_apply₀ hm.aemeasurable hn).trans h1
  exact h2.mono fun A hA => hA.loops

/-- A bounded Dirichlet domain is a bounded disc. -/
theorem bounded_disk {U : Window} (hU : IsDirichletDomain U) (hb : Bornology.IsBounded (points U)) :
    BoundedDisk U := by
  rcases hU with h | ⟨f, hf⟩
  · exact h
  · exfalso
    have ho : IsOpen (onSphere U ∪ {pole}) := hf.2.1.1
    have h1 := ((OnePoint.isOpen_iff_of_mem (show (OnePoint.infty : OnePoint ℂ) ∈ onSphere U ∪ {pole} from
      Or.inr rfl)).1 ho).2.isBounded
    have h2 : (OnePoint.some ⁻¹' (onSphere U ∪ {pole}) : Set ℂ) ⊆ points U := by
      rintro z (⟨w, hw, e⟩ | e)
      · rw [← OnePoint.coe_injective e]; exact hw
      · exact absurd e (OnePoint.coe_ne_infty z)
    refine NormedSpace.unbounded_univ ℝ ℂ ((hb.union h1).subset fun z _ => ?_)
    by_cases hz : z ∈ (OnePoint.some ⁻¹' (onSphere U ∪ {pole}) : Set ℂ)
    · exact Or.inl (h2 hz)
    · exact Or.inr hz

/-- **`S43.U6_1a`.** -/
theorem U6_1a_new : S43.U6_1a :=
  U6_1a_of_loops existsTwoValued fun _ hU hb c => layerIsLoops (bounded_disk hU hb) c

/-- D6.2a without hypotheses. -/
theorem D6_2a_full : S10.D6_2a := D6_2a_new U6_1a_new

/-- U6.2a without hypotheses. -/
theorem U6_2a_full : S10.U6_2a := U6_2a_new U6_1a_new

end CriticalFK.P201
