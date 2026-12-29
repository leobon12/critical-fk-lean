import CriticalFK.P201TrConn
import CriticalFK.P201Punct

/-! P201: both directions of the chart of an exterior window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace Bornology IGBlueprint CriticalFK.S10
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical

namespace CriticalFK.P201

/-- An open connected set stays connected without one point. -/
theorem conn_punct {C : Set ℂ} (hC : IsOpen C) (hc : IsPreconnected C) (q : ℂ) : IsPreconnected (C \ {q}) := by
  have hopen : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have h1 := Lib.N11_4Tgk.open_punct (hopen.isOpenMap _ hC) (hc.image _ hopen.continuous.continuousOn) q
  have e : pt '' C \ {pt q} = pt '' (C \ {q}) := by
    rw [image_sdiff hopen.injective, image_singleton]
  rw [e] at h1
  exact hopen.isInducing.isPreconnected_image.1 h1

variable {D U : Window} {q : ℂ} {f g : ℂ → ℂ}

theorem Punct.toD (P : Punct D U q f g) : Ch U D U (pn D q) g f where
  hV := le_rfl
  hW := pn_le D q
  hf := P.hg
  hg := P.hf
  gf := P.fg
  fg := P.gf
  rat n h := ⟨h, P.qr n⟩
  cc C h1 h2 h3 := by
    have e : C ∩ (pn D q : Set ℂ) = C \ {q} := by
      ext z; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h3 h.1, h.2⟩⟩
    rw [e]; exact conn_punct h1 h2 q
  nul := by
    refine measure_mono_null (t := {q}) (fun z hz => ?_) (measure_singleton q)
    by_contra h; exact hz.2 ⟨hz.1, h⟩

theorem Punct.toU (P : Punct D U q f g) : Ch D U (pn D q) U f g where
  hV := pn_le D q
  hW := le_rfl
  hf := P.hf
  hg := P.hg
  gf := P.gf
  fg := P.fg
  rat n h := h
  cc C h1 h2 h3 := by rw [inter_eq_left.2 h3]; exact h2
  nul := by simp

theorem Punct.bD (P : Punct D U q f g) : IsBounded (points D) := P.dir.2

theorem Punct.connD (P : Punct D U q f g) : IsConnected (points D)ᶜ :=
  (dirichlet_iff1.1 P.dir).2.2

/-- Into the disc. -/
theorem Punct.conn_toD (P : Punct D U q f g) {A : Layer} (hA : IsConnected (A.trace ∪ (points U)ᶜ)) :
    IsConnected ((tr U D U (pn D q) g f A).trace ∪ (points D)ᶜ) := by
  refine tr_conn P.toD (fun s hs h0 => ?_) (P.bD.closure.subset (tr_valid P.toD).2) hA P.uc.nonempty P.connD
  have : s = q := by by_contra h; exact h0 ⟨hs, h⟩
  subst this
  exact P.inf.mono_left (nhdsWithin_mono _ fun z hz => hz.2)

/-- The image of a set which avoids the point is bounded. -/
theorem Punct.bdd_toU (P : Punct D U q f g) {B : Layer} (hq : q ∉ B.trace) :
    IsBounded (tr D U (pn D q) U f g B).trace := by
  have h1 : ∀ᶠ w in cobounded ℂ, g w ∉ B.trace :=
    P.inf'.eventually (B.closed.isClosed.isOpen_compl.mem_nhds hq)
  have h2 : IsBounded {w | g w ∈ B.trace} := by
    rw [isBounded_def]
    filter_upwards [h1] with w hw using hw
  have h3 : IsBounded (closure (points U)ᶜ) := P.ub.closure
  refine IsBounded.union (h2.subset ?_).closure (h3.subset ?_)
  · rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    show g (f z) ∈ B.trace
    rwa [P.gf z hz0]
  · rw [← frontier_compl]; exact frontier_subset_closure

/-- Out of the disc. -/
theorem Punct.conn_toU (P : Punct D U q f g) {B : Layer} (hq : q ∉ B.trace)
    (hB : IsConnected (B.trace ∪ (points D)ᶜ)) :
    IsConnected ((tr D U (pn D q) U f g B).trace ∪ (points U)ᶜ) :=
  tr_conn P.toU (fun s hs h0 => absurd hs h0) (P.bdd_toU hq) hB P.connD.nonempty P.uc

theorem Punct.ring (P : Punct D U q f g) {B : Layer} (hq : q ∉ B.trace)
    (hB : IsConnected (B.trace ∪ (points D)ᶜ)) : Ring (off U (tr D U (pn D q) U f g B)) := by
  have e : (off U (tr D U (pn D q) U f g B) : Set ℂ)ᶜ = (tr D U (pn D q) U f g B).trace ∪ (points U)ᶜ := by
    ext z
    show ¬ (z ∈ points U ∧ z ∉ _) ↔ z ∈ _ ∨ ¬ z ∈ points U
    tauto
  rw [Ring, e]
  exact ⟨P.conn_toU hq hB, Or.inr ((P.bdd_toU hq).union P.ub)⟩

/-- Layers of `U` and of `D` which correspond. -/
def Cor (D U : Window) (g : ℂ → ℂ) (A B : Layer) : Prop :=
  ∀ w ∈ U, (w ∈ off U A ↔ g w ∈ off D B) ∧ layerMean U A w = layerMean D B (g w)

theorem Punct.cor_toU (P : Punct D U q f g) (B : Layer) : Cor D U g (tr D U (pn D q) U f g B) B :=
  fun _ hw => ⟨tr_off P.toU hw, tr_mean P.toU hw⟩

theorem Punct.cor_toD (P : Punct D U q f g) (A : Layer) : Cor D U g A (tr U D U (pn D q) g f A) :=
  fun w hw => by
    have h := P.hg.2.mapsTo hw
    have h1 := tr_off P.toD (A := A) h
    have h2 := tr_mean P.toD (A := A) h
    rw [P.fg w hw] at h1 h2
    exact ⟨h1.symm, h2.symm⟩

end CriticalFK.P201
