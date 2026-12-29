import CriticalFK.P1647Settle
import CriticalFK.P964

/-! P1337: what holds at a typical sample and a typical choice of marks; a child on which a request works is cut off by one
fixed jump request, from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1337
open I01 S08 P965 P1645 P872 P865 P1514 P1374 P1513
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- What is used of a sample and a choice of marks. -/
structure Env (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  ready : Ready p ω m
  keyed : ∀ A, P964.Keyed (P964.limT (p.limit ω) A)
  adm : eventuallyAdmissible p ω h m

theorem Env.typ (E : Env p ω h m) : Typ p ω m h :=
  ⟨E.ready.base, E.ready.conv.good, E.ready.quiet, E.adm.mono fun _ hj => hj.2.1⟩

theorem env_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : IsMarkedPrimaryExtraction p) (h : ℕ) :
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 → Env p z.1 h z.2 := by
  have X := P964.ext_raw hT hF hp
  have hs : ∀ᵐ ω ∂p.law, ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1 := by
    refine seeds_ae (fun j => (hp.1.2.1 j).2.1) fun j => ?_
    rw [(hp.1.2.1 j).2.2]
    exact P562.pairLaw_tape_ac _
  have pp := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hq := P1160.quiet_ae X.tree (X.conv.mono fun ω h => h.good)
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂p.law, q ω) → ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), q z.1 :=
    fun h => Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [up (P964.base_ae X), up X.conv, up (P964.keyed_ae hT hF X), up hs, hq] with z a1 a2 a3 a4 a5 ha
  exact ⟨⟨a1, a2, fun A => by have h := (a3 A).seed; first | exact h | exact h.1.ne', a5, a4⟩, a3, ha⟩

/-- The child `s` of `n` is cut off by the jump request `i`. -/
def Cut (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (n : S12.Address) (s i : ℕ) : Prop :=
  ∃ c z e, mosaicCaller x n = some c ∧ mosaicState x n (firstAt x P m q i) = some z ∧
    (mosaicTrace x n)[firstAt x P m q i]? = some e ∧ mosaicCaller x (P873.child n s) = some (detachedCaller x.2.1 c e)

theorem cut_ev (E : Env p ω h m) {s j0 : ℕ} {r0 : MosaicRequest} (hj : (mosaicRequests h)[j0]? = some r0)
    (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (ha : r0.address = P873.child n s) :
    ∃ i r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧
      ∀ᶠ j in atTop, Cut (p.finite j ω) (p.scale j) m (mosaicRequests h) n s i := by
  have T := E.typ
  have hu : Under (P873.child n s) r0.address := ha ▸ .refl
  obtain ⟨i, r, hi, hr, hjmp, hd⟩ := P1647.birth_request T E.adm hj h0 hf hu
  refine ⟨i, r, hi, hr, hjmp, ?_⟩
  subst hr
  filter_upwards [hd, sit_ev T, T.legal.at hi] with j h1 S hv
  obtain ⟨d, hd⟩ := S.caller (named_of_occurs ((occurs_of hj h0).up hu))
  obtain ⟨c, e, h2, h3, rfl⟩ := P1647.birth_full hd
  obtain ⟨z, hz, -⟩ := step_data h2 h3
  have h4 : firstAt (p.finite j ω) (p.scale j) m (mosaicRequests h) i = birthStep (p.finite j ω) r.address s := by
    rw [firstAt_eq hi]
    exact Option.some.inj ((jump_first hjmp hi hv).1.symm.trans h1)
  exact ⟨c, z, e, h2, by rw [h4]; exact hz, by rw [h4]; exact h3, hd⟩

/-- A caller of a working request has a target. -/
theorem alive_ev (E : Env p ω h m) {j0 : ℕ} {r0 : MosaicRequest} (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) :
    ∀ᶠ j in atTop, ∃ c u, mosaicCaller (p.finite j ω) r0.address = some c ∧ c.target (p.finite j ω).2.1 = some u := by
  filter_upwards [sit_ev E.typ] with j S
  have hn := named_of_occurs (occurs_of hj h0)
  obtain ⟨c, hc⟩ := S.caller hn
  obtain ⟨l, e, t, -, he, -⟩ := S.flag _ hn .zero trivial
  refine ⟨c, ?_⟩
  cases hu : c.target (p.finite j ω).2.1 with
  | none => simp [mosaicTrace, hc, callerTrace, hu] at he
  | some u => exact ⟨u, hc, rfl⟩

end CriticalFK.P1337
