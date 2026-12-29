import CriticalFK.P893Outline
import CriticalFK.P223EdgeLocal

/-! A local transition after the two charts have been flattened into the
same upper-half-plane coordinate. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P893
open P721 S49 ST3

theorem patch_of_flattened {h : PField} {D A B : Set ℂ}
    (u : FlatSide h D A) (v : FlatSide h D B)
    {I J : Set ℝ} (hI : I ⊆ u.I) (hJ : J ⊆ v.I)
    {F G : ℂ → ℂ} {a b : ℝ → ℝ}
    (hF : EdgeChart F u.W hWin I univ a)
    (hG : EdgeChart G v.W hWin J univ b)
    (cF : ContinuousOn F (points u.W ∪ onLine I))
    (rF : ∀ t ∈ I, F t = a t)
    (rG : ∀ t ∈ J, G t = b t)
    (same : ∀ z ∈ points u.W ∪ onLine I,
      ∀ w ∈ points v.W ∪ onLine J, F z = G w → u.f z = v.f w)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) (he : a x = b y) :
    ∃ p : Patch u v, x ∈ p.I := by
  obtain ⟨R, ρ, r, -, hR⟩ := S03A4.exists_refl (P88.flat_half isOpen_univ) hG hy
  have hiR := hR.inj (S03A4.edge_inj (P88.flat_half isOpen_univ) hG) hG.1.inj
  let O := R '' Metric.ball (y : ℂ) ρ
  let inv := Function.invFunOn R (Metric.ball (y : ℂ) ρ)
  obtain ⟨hO, hd⟩ := Lib.N79_1Cut.isOpen_image_and_inverse Metric.isOpen_ball hR.diff hiR
  have hxO : F x ∈ O := by
    rw [rF x hx, he, ← (hR.real y hR.center).2]
    exact mem_image_of_mem R hR.center
  obtain ⟨s, hs, hsF⟩ := Metric.mem_nhdsWithin_iff.1
    ((cF x (Or.inr ⟨x, hx, rfl⟩)).preimage_mem_nhdsWithin (hO.mem_nhds hxO))
  obtain ⟨t, ht, hflat⟩ := hF.2.1.2 x hx
  obtain ⟨q, hq, hqI⟩ := Metric.isOpen_iff.1 hF.2.1.1 x hx
  let δ := min s (min t q)
  have hδ : 0 < δ := lt_min hs (lt_min ht hq)
  have bs : Metric.ball (x : ℂ) δ ⊆ Metric.ball (x : ℂ) s :=
    Metric.ball_subset_ball (min_le_left _ _)
  have bt : Metric.ball (x : ℂ) δ ⊆ Metric.ball (x : ℂ) t :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have bq : Metric.ball x δ ⊆ Metric.ball x q :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  let V := P223.part u.W x δ
  let T := Ioo (x - δ) (x + δ)
  have hTV : V ≤ u.W := fun z hz => (P223.mem_part.1 hz).1
  have hTI : T ⊆ I := by
    intro z hz
    apply hqI (bq ?_)
    simpa only [Metric.mem_ball, Real.dist_eq, abs_lt] using
      (show -(δ) < z - x ∧ z - x < δ by constructor <;> linarith [hz.1, hz.2])
  have hdom : ∀ z ∈ Metric.ball (x : ℂ) δ, z ∈ points u.W ↔ 0 < z.im := by
    intro z hz
    have hez := Set.ext_iff.1 hflat z
    simpa only [mem_inter_iff, bt hz, and_true, true_and, mem_ofPred_eq] using hez
  have hflatV : FlatEdge V T := P223.part_flat hdom
  have hFO : MapsTo F (points V ∪ onLine T) O := by
    rintro z (hz | ⟨z, hz, rfl⟩)
    · exact hsF ⟨bs (P223.mem_part.1 hz).2, Or.inl (hTV hz)⟩
    · exact hsF ⟨bs (P223.real_mem.2 hz), Or.inr ⟨z, hTI hz, rfl⟩⟩
  let ψ := inv ∘ F
  have hinv (z : ℂ) (hz : z ∈ points V ∪ onLine T) :
      ψ z ∈ Metric.ball (y : ℂ) ρ ∧ R (ψ z) = F z :=
    ⟨Function.invFunOn_mem (hFO hz), Function.invFunOn_eq (hFO hz)⟩
  have hu (z : ℂ) (hz : z ∈ points V) :
      ψ z ∈ points v.W ∧ G (ψ z) = F z := by
    obtain ⟨hb, heq⟩ := hinv z (Or.inl hz)
    have hp : 0 < (R (ψ z)).im := heq ▸ hF.1.maps (hTV hz)
    have hp' := hR.upper hb hp
    exact ⟨(hR.dom _ hb).2 hp', (hR.eqOn _ hb hp').symm.trans heq⟩
  have hr (z : ℝ) (hz : z ∈ T) :
      ψ z = ((ψ z).re : ℂ) ∧ (ψ z).re ∈ J ∧ G (ψ z) = F z := by
    obtain ⟨hb, heq⟩ := hinv z (Or.inr ⟨z, hz, rfl⟩)
    have him : (R (ψ z)).im = 0 := by rw [heq, rF z (hTI hz), Complex.ofReal_im]
    have hz0 : (ψ z).im = 0 := by
      rcases lt_trichotomy (ψ z).im 0 with h | h | h
      · exact (lt_irrefl 0 (him ▸ hR.low _ hb h)).elim
      · exact h
      · exact (lt_irrefl 0 (him ▸ hR.up _ hb h)).elim
    have hre : ψ z = ((ψ z).re : ℂ) := Complex.ext (by simp) (by simp [hz0])
    have hb' : (((ψ z).re : ℝ) : ℂ) ∈ Metric.ball (y : ℂ) ρ := hre ▸ hb
    have hj := (hR.real (ψ z).re hb').1
    refine ⟨hre, hj, ?_⟩
    calc G (ψ z) = G ((ψ z).re : ℂ) := congrArg G hre
      _ = (b (ψ z).re : ℂ) := rG _ hj
      _ = R ((ψ z).re : ℂ) := (hR.real _ hb').2.symm
      _ = R (ψ z) := congrArg R hre.symm
      _ = F z := heq
  have cp : ContinuousOn ψ (points V ∪ onLine T) :=
    hd.continuousOn.comp (cF.mono (union_subset_union hTV (image_mono hTI))) hFO
  let p : Patch u v :=
    { W := V
      sub := hTV
      I := T
      edge := hflatV
      subset := hTI.trans hI
      ψ := ψ
      g := fun z => (ψ z).re
      chart := ⟨⟨hd.comp (hF.1.diff.mono hTV) (fun z hz => hFO (Or.inl hz)),
        fun z hz w hw hezw => hF.1.inj (hTV hz) (hTV hw)
          ((hinv z (Or.inl hz)).2.symm.trans
            ((congrArg R hezw).trans (hinv w (Or.inl hw)).2)),
        fun z hz => (hu z hz).1⟩, hflatV, fun z hz =>
          ⟨hJ (hr z hz).2.1, (hr z hz).1 ▸
            ((cp z (Or.inr ⟨z, hz, rfl⟩)).mono subset_union_left)⟩⟩
      bulk := fun z hz => (same z (Or.inl (hTV hz)) (ψ z)
        (Or.inl (hu z hz).1) (hu z hz).2.symm).symm
      boundary := fun z hz => by
        have hh := same z (Or.inr ⟨z, hTI hz, rfl⟩) (ψ z)
          (Or.inr ⟨(ψ z).re, (hr z hz).2.1, (hr z hz).1.symm⟩) (hr z hz).2.2.symm
        exact ((congrArg v.f (hr z hz).1).symm.trans hh.symm) }
  exact ⟨p, by change x - δ < x ∧ x < x + δ; constructor <;> linarith⟩

end CriticalFK.P893

#print axioms CriticalFK.P893.patch_of_flattened
