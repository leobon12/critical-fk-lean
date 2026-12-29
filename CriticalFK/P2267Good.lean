import CriticalFK.P2244Ring

/-! P2267: late stages of a typical sample at which the disk cut off by EVERY designated jump has a triangle, and no child with a name is born at step 0 (`Full`). `Best`: a good realization
of a code with this property; almost every stable chart shows one (`best_ae`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2267
open S08 I01 S03 P873 P872 P865 P1514 P2244

/-- Disks of designated jumps have a triangle; births are not at step 0. -/
structure Full (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop where
  flag : ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → r.isJump = true → ∃ (e : PeelEvent (ST1.representative x.2.1.1.1)) (t : ST1.Flag (ST4.size x.1)),
    (mosaicTrace x r.address)[firstAt x P m q i]? = some e ∧ (.inl t) ∈ range e.child.dart
  birth : ∀ n, Named q n → ∀ s, Occurs q (child n s) → birthStep x n s ≠ 0

section limit
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}
open P1153 P1374 P1160

/-- **Late stages are full.** -/
theorem full_ev (H : Typ p ω m h) : ∀ᶠ j in atTop, Full (p.finite j ω) (p.scale j) (mosaicRequests h) m := by
  have g := H.base
  have h1 : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → r.isJump = true →
      ∃ (e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)) (t : ST1.Flag (ST4.size (p.finite j ω).1)),
        (mosaicTrace (p.finite j ω) r.address)[firstAt (p.finite j ω) (p.scale j) m (mosaicRequests h) i]? = some e ∧ (.inl t) ∈ range e.child.dart := by
    refine P2134.fin_ev fun i r hi => ?_
    by_cases hr : r.isJump = true
    swap; · exact .of_forall fun j h => absurd h hr
    obtain ⟨a, v, hv, hf⟩ := node_of H (named_addr hi)
    obtain ⟨I, τ, E⟩ := lab_ends H hv hf (u := .first i) ⟨r, hi, rfl, .inr (.inl hr)⟩
    obtain ⟨h0, hI⟩ := E.jump (.inl ⟨i, r, rfl, hi, hr⟩)
    filter_upwards [E.eq, jump_flag g H.good hv hf (top_of E.life.le) h0 hI] with j k1 ⟨e, t, k2, k3⟩ _
    change firstAt _ _ _ _ _ = _ at k1
    exact ⟨e, t, by rw [k1]; exact k2, k3⟩
  have h2 : ∀ᶠ j in atTop, ∀ n ∈ {n | Named (mosaicRequests h) n}, ∀ s ∈ {s | Occurs (mosaicRequests h) (child n s)}, birthStep (p.finite j ω) n s ≠ 0 := by
    refine (named_finite _).eventually_all.2 fun n hn => (births_finite _ n).eventually_all.2 fun s hs => ?_
    obtain ⟨a, v, hv, hf⟩ := node_of H hn
    obtain ⟨I, τ, E, -⟩ := birth_ends H hv hf hs
    obtain ⟨h0, hI⟩ := E.jump (.inr ⟨s, rfl⟩)
    have e0 : P1374.End p ω a v (fun _ => 0) 0 := .inl ⟨G_zero _, fun j => by simp⟩
    filter_upwards [E.eq, P1648.ne_jump H hv h0 hI e0 (by rintro rfl; exact h0 (G_zero _))] with j k1 k2
    change birthStep _ _ _ = _ at k1
    rw [k1]; exact k2.1.symm
  filter_upwards [h1, h2] with j k1 k2
  exact ⟨k1, fun n hn s hs => k2 n hn s hs⟩
end limit

/-- A good realization of a code which is full. -/
structure Best (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  firm : Firm c x P m
  full : Full x P (P865.reqs c) m

/-- Almost every stable chart shows such realizations (copy of `P2244.firm_ae`). -/
theorem best_ae (C : P1856.Case) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : ∀ᵐ s ∂C.law,
    (∀ᶠ j in atTop, C.c.Realized (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2) → ∃ x P m, Best C.c x P m := by
  have := P599.Cut.markLaw_sfinite
  have hx := C.blocks.1
  have := (P589.surface_core C.kind C.x hx).1
  have hb := P1692.base_ae (P1621.kind_of_surface hx) h1 h3
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    P1160.quiet_ae (P1819.tree_measurable hx) (hb.mono fun ω h => h.2), P2123.distinct_ae C.x.primary.law] with s a1 a2 a3 hR
  have H : P1514.Typ C.x.primary s.1 s.2 C.c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  obtain ⟨j, k1, k2, k3, k4⟩ := (hR.and ((P1514.sit_ev H).and ((tight_ev H).and (full_ev H)))).exists
  exact ⟨_, _, _, ⟨k1, k2, k3, a3⟩, k4⟩

end CriticalFK.P2267
