import CriticalFK.P2286Whole
import CriticalFK.P2286Class
import CriticalFK.P2286Goal
import CriticalFK.P2116
import CriticalFK.P2188Unique

/-! P2286: **from proportional limits to equal transports** (`transports_eq`), at two points x, y with regular charts. If one transport differs for infinitely many sizes, take an ultrafilter on these sizes; both sequences are one `P2115.Duo`,
along which orientation, ranks and signs are constant (`to_all`), as the marked places have proportional limits (`even_of`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2286
open I01 P598 P1995 P2067 P2069 P2114
open P2116 (Fit port)

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {c : FiniteChartCode} {h' : ℕ} {p : Ω × MosaicMarks} {p' : Ω' × MosaicMarks}

/-- `Order` contains `FarOrder`. -/
theorem far_of {X Y : ℕ → Stage} (h0 : ∀ᶠ j in atTop, 0 < (X j).P) (O : P2069.Order X Y) : P2113.FarOrder X Y := by
  intro i n q q' l _ _ δ hδ h
  filter_upwards [h0, h, O i n q' q l] with j a1 a2 a3 v v' w w' F
  have h1 := a2 v v' w w' F
  have h2 := a3 v' v w' w F.2.1 F.1 F.2.2.2 F.2.2.1
  have h3 : v < v' := by
    have : (v : ℝ) < v' := lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hδ a1)) h1
    exact_mod_cast this
  by_contra h4
  exact absurd (h2.2 (not_lt.1 h4)) (not_le.2 h3)

/-- What is known at two points with charts of the same form. -/
structure Two (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (c : FiniteChartCode) (h' : ℕ) (p : Ω × MosaicMarks) (p' : Ω' × MosaicMarks) : Prop where
  fitx : Fit x.primary p.1 p.2 c.key.requests
  fity : Fit y.primary p'.1 p'.2 h'
  real : ∀ᶠ j in atTop, c.Realized (x.primary.finite j p.1) (x.primary.scale j) p.2
  form : SameForm (mosaicRequests c.key.requests) (mosaicRequests h')
  clock : Clock (stages x c.key.requests p) (stages y h' p')
  walk : Walk (stages x c.key.requests p) (stages y h' p')
  rigid : P2069.Rigid (stages x c.key.requests p) (stages y h' p')
  order : P2069.Order (stages x c.key.requests p) (stages y h' p')
  ptx : P2113.Pt x.primary p c.key.requests
  pty : P2113.Pt y.primary p' h'

/-- Both sequences as one family. -/
def Two.duo (T : Two x y c h' p p') (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : P2115.Duo where
  A := fun b => match b with
    | false => ⟨Ω, _, x.primary, p.1, p.2, c.key.requests⟩
    | true => ⟨Ω', _, y.primary, p'.1, p'.2, h'⟩
  E := fun b => by cases b; exacts [T.fitx.env, T.fity.env]
  U := U
  top := hU
  form := T.form
  clock := T.clock
  walk := T.walk
  rigid := T.rigid
  order := T.order
  real := ⟨c, rfl, T.real⟩

theorem Two.runs (T : Two x y c h' p p') (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : Runs (T.duo U hU) :=
  ⟨T.ptx, T.pty, T.form, T.clock, T.walk, far_of (T.ptx.site.ready.base.scale.eventually_gt_atTop 0) T.order⟩

/-- **The transports agree**, if marked places have proportional limits. -/
theorem carry_eq (T : Two x y c h' p p') {lam : ℝ} (hl : 0 < lam) (hE : ∀ U hU, Even (T.duo U hU) lam) (i k i' k' : ℕ) :
    ∀ᶠ j in atTop, (stages y h' p' j).carry i k i' k' = (stages x c.key.requests p j).carry i k i' k' := by
  by_contra hn
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, S = {j | ¬ (stages y h' p' j).carry i k i' k' = (stages x c.key.requests p j).carry i k i' k'} := ⟨_, rfl⟩
  have hf : ∃ᶠ j in atTop, j ∈ S := by rw [hS]; exact not_eventually.1 hn
  have ne : (atTop ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.1 hf
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ⊓ 𝓟 S := Ultrafilter.exists_le _
  have hbad : ∀ᶠ j in (U : Filter ℕ), j ∈ S := le_principal_iff.1 (hU.trans inf_le_right)
  obtain ⟨j₀, h0⟩ := hbad.exists
  rw [hS] at h0
  let D := T.duo U (hU.trans inf_le_left)
  have NQ := nums (T.runs U (hU.trans inf_le_left)) hl (hE U (hU.trans inf_le_left))
  have G : ∀ b, P1338.Good (D.A b).p (D.A b).ω (D.A b).h (D.A b).m := fun b => by cases b; exacts [T.fitx.good, T.fity.good]
  have K : ∀ b, ∃ l, ∀ᶠ j in atTop, chartMarkKeys ((D.A b).p.finite j (D.A b).ω) (D.A b).h = l := fun b => by cases b; exacts [T.fitx.keys, T.fity.keys]
  -- the consumers of the piece i
  have fin : (∀ k < 2, FromK (cls D lam) i k) → False := fun P => by
    obtain ⟨t, ht⟩ := to_all (D := D) G K NQ P k i' k'
    obtain ⟨j, h1, h2, h3⟩ := (hbad.and (P2115.Duo.pair (D := D) ht)).exists
    rw [hS] at h1
    exact h1 (h3.trans h2.symm)
  -- a piece without interfaces
  have quiet : (∀ r, (mosaicRequests c.key.requests)[i]? = some r → r.isSweep = false ∧ r.isChunk = false) → False := fun hq => by
    refine h0 ?_
    have q : (stages x c.key.requests p j₀).carry i k i' k' = (false,[]) := P965.quiet_read (P965.quiet_port hq)
    have q' : (stages y h' p' j₀).carry i k i' k' = (false,[]) := P965.quiet_read (P965.quiet_port fun r' hr' => by
      obtain ⟨r, hr⟩ : ∃ r, (mosaicRequests c.key.requests)[i]? = some r := ⟨_, List.getElem?_eq_getElem (by rw [← T.form.length]; exact (List.getElem?_eq_some_iff.1 hr').1)⟩
      have h1 := (T.form.form i r r' hr hr').1
      have h2 := hq r hr
      cases r <;> cases r' <;> first | exact h1.elim | exact ⟨rfl, rfl⟩ | (cases h2.1; done) | cases h2.2)
    rw [q, q']
  cases hr : (mosaicRequests c.key.requests)[i]? with
  | none => exact quiet fun r h => by rw [hr] at h; cases h
  | some r =>
    by_cases k1 : r.isSweep = true
    · exact fin fun k hk => from_sweep NQ hr k1 hk
    by_cases k2 : r.isChunk = true
    · exact fin fun k _ => from_slice NQ hr k2 k
    exact quiet fun r' h => by rw [hr] at h; cases h; exact ⟨by simpa using k1, by simpa using k2⟩

/-- **The two codes have the same transports.** -/
theorem transports_eq (T : Two x y c h' p p') {lam : ℝ} (hl : 0 < lam) (hE : ∀ U hU, Even (T.duo U hU) lam) {c' : FiniteChartCode} (hc : c'.key.requests = h')
    (hR : ∀ᶠ j in atTop, c'.Realized (y.primary.finite j p'.1) (y.primary.scale j) p'.2) : c'.transports = c.transports := by
  subst hc
  have all : ∀ᶠ j in atTop, ∀ s ∈ chartPorts c.key.requests true, ∀ t ∈ chartPorts c.key.requests false,
      P965.transportRead (y.primary.finite j p'.1) (y.primary.scale j) c'.key.requests p'.2 s t = P965.transportRead (x.primary.finite j p.1) (x.primary.scale j) c.key.requests p.2 s t := by
    refine (eventually_all_finite (List.finite_toSet (chartPorts c.key.requests true))).2 fun s hs => (eventually_all_finite (List.finite_toSet (chartPorts c.key.requests false))).2 fun t ht => ?_
    obtain ⟨i, b, k⟩ := s
    obtain ⟨i', b', k'⟩ := t
    have hb : ∀ {o : Bool} {q : BoundaryPort}, q ∈ chartPorts c.key.requests o → q.2.1 = o := fun {o q} h => by
      unfold chartPorts at h
      obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
      unfold piecePorts at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> rw [h]
    obtain rfl : b = true := hb hs
    obtain rfl : b' = false := hb ht
    exact carry_eq T hl hE i k i' k'
  obtain ⟨j, h1, h2, h3⟩ := (all.and (T.real.and hR)).exists
  have e1 := congrArg FiniteChartCode.transports h2.2
  have e2 := congrArg FiniteChartCode.transports h3.2
  rw [← e1, ← e2]
  change (chartPorts c'.key.requests true).flatMap _ = (chartPorts c.key.requests true).flatMap _
  rw [chart_ports T.form true]
  refine List.flatMap_congr fun s hs => ?_
  rw [chart_ports T.form false]
  exact List.map_congr_left fun t ht => congrArg Prod.snd (h1 s hs t ht)

/-! ### Proportional limits -/

/-- **The limits of marked places are proportional**: from the limits in the two trees and the scaling of the places. -/
theorem even_of (T : Two x y c h' p p') {m : ℕ} {r : ℝ} (S : P1860.Fit x p.1) (F' : TreeFine (surfaceInput y p'.1)) (hx : LimitsAt x c.key.requests p) (hy : LimitsAt y h' p')
    (names : ∀ i n, ∃ b, Encodable.encode b < m ∧ TreeName (surfaceInput x p.1) ((stages x c.key.requests p 0).addr i n) b ∧ TreeName (surfaceInput y p'.1) ((stages y h' p' 0).addr i n) b)
    (scale : ∀ (f : Spot) (b : S12.Address) (l : Loc) (W : ℝ), Encodable.encode b < m → LReads (surfaceInput y p'.1) (mosaicRequests h') p'.2 (cutsOf (mosaicRequests h') p'.2) f b l W →
      ∃ V, LReads (surfaceInput x p.1) (mosaicRequests c.key.requests) p.2 (cutsOf (mosaicRequests c.key.requests) p.2) f b l V ∧ W = V / r) (U hU) : Even (T.duo U hU) r⁻¹ := by
  intro q l i n w w' h1 h2
  have F := P2135.tree_fine S
  have h1 : ∀ᶠ j in (U : Filter ℕ), Reads (stages x c.key.requests p j) q ((stages x c.key.requests p j).addr i n) l (w j) := h1
  have h2 : ∀ᶠ j in (U : Filter ℕ), Reads (stages y h' p' j) q ((stages y h' p' j).addr i n) l (w' j) := h2
  obtain ⟨b, hb, b1, b2⟩ := names i n
  obtain ⟨b₁, V, d1, d2, d3⟩ := hx i n q l (Frequently.filter_mono (h1.mono fun j h => ⟨_, h⟩).frequently hU)
  obtain ⟨b₂, W, e1, e2, e3⟩ := hy i n q l (Frequently.filter_mono (h2.mono fun j h => ⟨_, h⟩).frequently hU)
  obtain rfl := name_unique F _ b1 d1
  obtain rfl := name_unique F' _ b2 e1
  obtain ⟨V', v1, rfl⟩ := scale q b l W hb e2
  obtain rfl := P2188.reads_unique S q b b l _ _ rfl d2 v1
  have lim : ∀ {P : ℕ → ℝ} {R : ℕ → ℤ → Prop} {w : ℕ → ℤ} {V : ℝ}, (∀ ε > 0, ∀ᶠ j in atTop, ∀ v : ℤ, R j v → |(v : ℝ) / P j - V| ≤ ε) → (∀ᶠ j in (U : Filter ℕ), R j (w j)) →
      Tendsto (fun j => (w j : ℝ) / P j) (U : Filter ℕ) (𝓝 V) := fun {P R w V} a b => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hU (a (ε / 2) (half_pos hε)), b] with j a b
    rw [Real.dist_eq]
    exact (a _ b).trans_lt (half_lt_self hε)
  refine ⟨V, lim d3 h1, ?_⟩
  have := lim e3 h2
  rwa [div_eq_inv_mul] at this

end
end CriticalFK.P2286
#print axioms CriticalFK.P2286.transports_eq
#print axioms CriticalFK.P2286.even_of
