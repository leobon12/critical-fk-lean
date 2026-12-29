import CriticalFK.P1345Cov
import CriticalFK.P1647Main

/-! P1345: from the rim of a caller to its two sides at the start. A caller which is not fresh keeps the values, a fresh one
changes them by at most ten. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P799 P961 P965 P1645 P1647 P1514
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)} {B : ℤ}

/-- All slots of a fresh caller are eligible. -/
theorem fresh_all {x : PalmSample} (n : S12.Address) : ∀ {d}, mosaicCaller x n = some d → d.fresh = true → d.eligible = d.disk.boundary := by
  induction n using P964.name_induction with
  | h0 => intro d h hf; obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inl rfl) h; rfl
  | h1 => intro d h hf; obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inr rfl) h; rfl
  | h2 n s ih =>
    intro d h hf
    obtain ⟨d0, -, e, -, rfl⟩ := P964.child_call h
    revert hf
    unfold detachedCaller
    split
    · intro _; rfl
    · dsimp only
      split_ifs
      · intro _; rfl
      · intro hf; cases hf

theorem active_named (hn : Active c n) : Named (mosaicRequests c.key.requests) n := by
  obtain ⟨r, hr, rfl, he⟩ := hn
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  exact named_of_occurs (occurs_of hi (by rintro ⟨_, _, rfl⟩; cases he))

section source
variable (H : Ctx p c z δ y)
include H

/-- The source of a fresh caller on which a piece works is a coordinate, with the value 0. -/
theorem source_val (hn : Active c n) (hf : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j z.1) n = some d ∧ d.fresh = true) :
    VOn p c z δ y (fun j => sourceAt (p.finite j z.1) n) 0 := by
  obtain ⟨j, hx, d, hd, hdf⟩ := (H.real.and hf).exists
  have hkey : chartKey (p.finite j z.1) c.key.requests = c.key := congrArg FiniteChartCode.key hx.2
  have hmark : (n, 0) ∈ c.key.marks := by
    rw [← hkey]
    obtain ⟨r, hr, ha, he⟩ := hn
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨r, hr, ?_⟩)
    have h1 : poolBirth (p.finite j z.1) n = n := by
      have hu := hx.1.2.2.2.2.2.2.2.2.2 r hr r hr
      rw [ha] at hu
      rw [P964.poolBirth_eq hd hu (J := n.length) ⟨le_rfl, by rw [List.take_length, hd, Option.map_some, hdf], fun i h1 h2 => by omega⟩, List.take_length]
    have h2 : (n, 0) ∈ callerMarkKeys (p.finite j z.1) r.address := by
      rw [ha]; unfold callerMarkKeys; rw [h1]; exact List.mem_cons_self
    cases r with
    | central a b => cases he
    | terminal a t => cases t <;> first | exact h2 | cases he
    | _ => exact h2
  have hm : S12.CoordinateKey.freshMark (Encodable.encode n) 0 ∈ c.key.schema.first :=
    List.mem_append_right _ (List.mem_map.2 ⟨(n, 0), hmark, rfl⟩)
  have hl := List.idxOf_lt_length_iff.mpr hm
  have he : c.key.schema.first[(⟨_, hl⟩ : Fin c.key.schema.first.length)] = .freshMark (Encodable.encode n) 0 := List.getElem_idxOf hl
  refine ⟨.first ⟨_, hl⟩, ?_, H.point.source _ _ he⟩
  filter_upwards [hf] with j ⟨d, hd, _⟩
  change _ = coordY p c z j ⟨_, hl⟩
  simp only [coordY, chartCoordinates, he, Encodable.encodek, Option.getD_some, birthMarkValue, sourceAt, hd, Option.map_some]

/-- The rim, the source and the target of a caller on which a piece works. -/
theorem target_val (hn : Active c n) : ∃ (g : Prop) (T N : ℤ), VOn p c z δ y (fun j => targetAt (p.finite j z.1) n) T ∧
    VOn p c z δ y (fun j => rimLen (p.finite j z.1) n) N ∧ (N = 2 ∨ N = 3) ∧ (¬ g → T = 1) ∧ (T = 1 ∨ T = 1 - N) ∧
    ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j z.1) n = some d ∧ (d.fresh = true ↔ g) ∧
      rimLen (p.finite j z.1) n = sideLen (p.finite j z.1) n 0 .left + sideLen (p.finite j z.1) n 0 .right + 2 ∧
      (targetAt (p.finite j z.1) n = sourceAt (p.finite j z.1) n + sideLen (p.finite j z.1) n 0 .left + 1 ∨
        targetAt (p.finite j z.1) n = sourceAt (p.finite j z.1) n + sideLen (p.finite j z.1) n 0 .left + 1 - rimLen (p.finite j z.1) n) ∧
      (¬ g → sourceAt (p.finite j z.1) n = 0) := by
  have hnm := active_named hn
  obtain ⟨g, hg⟩ := fresh_fixed H.env hnm
  have hp := trace_pos H.env hnm
  have hh : Here p z.1 n := hp.mono fun j ⟨d, h, _⟩ => ⟨d, h⟩
  obtain ⟨N, hN, vN⟩ := rim_val H hn hh
  obtain ⟨vL, -⟩ := birth_val H hn
  have R := rim_ev H.env.set.ready hh
  have call : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j z.1) n = some d ∧ 0 < (mosaicTrace (p.finite j z.1) n).length ∧ (d.fresh = true ↔ g) := by
    filter_upwards [hg, hp] with j h1 ⟨d, h2, h3⟩
    rw [h2] at h1
    exact ⟨d, h2, h3, by simpa using h1⟩
  have h0 : ¬ g → ∀ᶠ j in atTop, sourceAt (p.finite j z.1) n = 0 := fun hng => call.mono fun j ⟨d, h1, _, h2⟩ => by
    have : d.fresh = false := by simpa using fun h => hng (h2.1 h)
    simp [sourceAt, h1, source_old n h1 this]
  have vS : VOn p c z δ y (fun j => sourceAt (p.finite j z.1) n) 0 := by
    by_cases h : g
    · exact source_val H hn (call.mono fun j ⟨d, h1, _, h2⟩ => ⟨d, h1, h2.2 h⟩)
    · exact (VOn.const 0).congr ((h0 h).mono fun j hj => hj.symm)
  have C := cls H.env.set n
  have kS : KK p z.1 c.key.requests z.2 n fun j => sourceAt (p.finite j z.1) n := .source n
  have rng : ∀ᶠ j in atTop, 0 ≤ sourceAt (p.finite j z.1) n ∧ sourceAt (p.finite j z.1) n < rimLen (p.finite j z.1) n := by
    filter_upwards [hp] with j ⟨d, h1, h2⟩
    obtain ⟨w, Q, -⟩ := rim_of h1 h2
    exact ⟨Q.source.1, Q.source.2.1⟩
  have fact : ∀ (T : ℤ), VOn p c z δ y (fun j => targetAt (p.finite j z.1) n) T → (¬ g → T = 1) → (T = 1 ∨ T = 1 - N) →
      (∀ᶠ j in atTop, targetAt (p.finite j z.1) n = sourceAt (p.finite j z.1) n + sideLen (p.finite j z.1) n 0 .left + 1 ∨
        targetAt (p.finite j z.1) n = sourceAt (p.finite j z.1) n + sideLen (p.finite j z.1) n 0 .left + 1 - rimLen (p.finite j z.1) n) →
      ∃ (g : Prop) (T N : ℤ), VOn p c z δ y (fun j => targetAt (p.finite j z.1) n) T ∧
        VOn p c z δ y (fun j => rimLen (p.finite j z.1) n) N ∧ (N = 2 ∨ N = 3) ∧ (¬ g → T = 1) ∧ (T = 1 ∨ T = 1 - N) ∧
        ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j z.1) n = some d ∧ (d.fresh = true ↔ g) ∧
          rimLen (p.finite j z.1) n = sideLen (p.finite j z.1) n 0 .left + sideLen (p.finite j z.1) n 0 .right + 2 ∧
          (targetAt (p.finite j z.1) n = sourceAt (p.finite j z.1) n + sideLen (p.finite j z.1) n 0 .left + 1 ∨
            targetAt (p.finite j z.1) n = sourceAt (p.finite j z.1) n + sideLen (p.finite j z.1) n 0 .left + 1 - rimLen (p.finite j z.1) n) ∧
          (¬ g → sourceAt (p.finite j z.1) n = 0) := by
    intro T h1 h2 h3 h4
    refine ⟨g, T, N, h1, vN, hN, h2, h3, ?_⟩
    have h0' : ∀ᶠ j in atTop, ¬ g → sourceAt (p.finite j z.1) n = 0 := by
      by_cases h : g
      · exact .of_forall fun j k => (k h).elim
      · exact (h0 h).mono fun j hj _ => hj
    filter_upwards [call, R, h4, h0'] with j ⟨d, k1, _, k2⟩ k3 k4 k5
    exact ⟨d, k1, k2, k3.1, k4, k5⟩
  rcases C.le (seen_rim H.env.set hh) (C.addc (C.add kS (Seen.side n .left)) 1) with h1 | h1
  · -- the target stands before the source
    have e : ∀ᶠ j in atTop, targetAt (p.finite j z.1) n =
        sourceAt (p.finite j z.1) n + sideLen (p.finite j z.1) n 0 .left + 1 - rimLen (p.finite j z.1) n := by
      filter_upwards [R, h1, rng] with j k1 k2 k3
      have k4 : (0 : ℤ) ≤ sideLen (p.finite j z.1) n 0 .right := Int.natCast_nonneg _
      rw [k1.2, ← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    refine fact _ ((((vS.add vL).add (.const 1)).sub vN).congr (e.mono fun j hj => hj.symm)) (fun hng => ?_) (.inr (by ring)) (e.mono fun j hj => .inr hj)
    obtain ⟨j, k1, k2, k3, k4⟩ := (R.and (h1.and ((h0 hng).and rng))).exists
    have k5 : (0 : ℤ) ≤ sideLen (p.finite j z.1) n 0 .right := Int.natCast_nonneg _
    omega
  · have e : ∀ᶠ j in atTop, targetAt (p.finite j z.1) n = sourceAt (p.finite j z.1) n + sideLen (p.finite j z.1) n 0 .left + 1 := by
      filter_upwards [R, h1, rng] with j k1 k2 k3
      have k4 : (0 : ℤ) ≤ sideLen (p.finite j z.1) n 0 .left := Int.natCast_nonneg _
      rw [k1.2, Int.emod_eq_of_lt (by omega) (by omega)]
    exact fact 1 (((vS.add vL).add (.const 1)).congr (e.mono fun j hj => hj.symm)) (fun _ => rfl) (.inl rfl) (e.mono fun j hj => .inl hj)
end source

/-- The element of the side s which belongs to an element of the rim, for the lift k. -/
def lift (p : PrimaryData Ω) (z : Ω × MosaicMarks) (n : S12.Address) (s : F14.Side) (k : ℤ) (a : El) : El :=
  (fun j => a.1 j + a.2 * (targetAt (p.finite j z.1) n + dir s + k * rimLen (p.finite j z.1) n), a.2 * dir s)

theorem dir_sg (s : F14.Side) : Sg (dir s) := by cases s <;> simp [dir, Sg]

theorem Sg.mul {a b : ℤ} (h : Sg a) (h' : Sg b) : Sg (a * b) := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [Sg]

theorem pos_eq (T : ℤ) (s : F14.Side) (h : ℤ) : pos T s h = T + dir s + dir s * h := by cases s <;> simp only [pos, dir] <;> ring

theorem Sg.abs {τ : ℤ} (h : Sg τ) (x : ℤ) : |τ * x| = |x| := by rcases h with rfl | rfl <;> simp

theorem lift_ok (H : Ctx p c z δ y) (hh : Here p z.1 n) {T N : ℤ} (hT : VOn p c z δ y (fun j => targetAt (p.finite j z.1) n) T)
    (hN : VOn p c z δ y (fun j => rimLen (p.finite j z.1) n) N) {B B' : ℤ} {a : El} (ha : ElR p c z δ y n B a) (s : F14.Side) {k : ℤ}
    (hk : k = 0 ∨ k = 1 ∨ k = -1) (hB : B + |T - 1 + k * N| ≤ B') : ElS p c z δ y n s B' (lift p z n s k a) := by
  obtain ⟨h1, h2, v, h3, h4⟩ := ha
  have C := cls H.env.set n
  have kk : KK p z.1 c.key.requests z.2 n fun j => k * rimLen (p.finite j z.1) n := (seen_rim H.env.set hh).zsmul k
  have vk : VOn p c z δ y (fun j => k * rimLen (p.finite j z.1) n) (k * N) := by
    rcases hk with rfl | hk
    · simpa using VOn.const (p := p) (c := c) (z := z) (δ := δ) (y := y) 0
    · exact hN.sgn hk
  refine ⟨h1.mul (dir_sg s), C.add h2 (C.sgn (C.add (C.addc (seen_target H.env.set hh) _) kk) h1), _,
    ?_, h4.add (((hT.add (.const (dir s))).add vk).sgn h1)⟩
  have e : v + a.2 * (T + dir s + k * N) - tw s (a.2 * dir s) = v + a.2 * (T - 1 + k * N) := by
    cases s <;> simp only [tw, dir] <;> ring
  change |v + a.2 * (T + dir s + k * N) - tw s (a.2 * dir s)| ≤ B'
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [h1.abs]; omega

/-- **From the rim to the sides at the start.** -/
theorem RimC.anch (H : Ctx p c z δ y) (A : RimC p c z δ y B S n) (hn : Active c n) : AnchC p c z δ y B S n .start := by
  obtain ⟨ρ, hρ, L, hL, hc⟩ := A.rim
  obtain ⟨g, T, N, vT, vN, hN, hT1, hT, F⟩ := target_val H hn
  have hh : Here p z.1 n := A.live.mono fun _ ⟨d, h, _⟩ => ⟨d, h⟩
  have both : ∀ᶠ j in atTop, ∃ d w, mosaicCaller (p.finite j z.1) n = some d ∧ 0 < (mosaicTrace (p.finite j z.1) n).length ∧
      Rim (p.finite j z.1) n d.disk.boundary w ∧ w.disk = d.disk ∧ OldBoundary (Lb (S j)) d.disk := by
    filter_upwards [A.live] with j ⟨d, h1, h2, h3⟩
    obtain ⟨w, R, h4⟩ := rim_of h1 h2
    exact ⟨d, w, h1, h2, R, h4, h3⟩
  let L' : Bool → F14.Side → List El := fun b s =>
    if g then (if b then (L false).flatMap fun a => [lift p z n s 0 a, lift p z n s 1 a, lift p z n s (-1) a] else [])
    else (L b).map (lift p z n s 0)
  have fr : ∀ {b s k} {a : El}, g → b = true → (k = 0 ∨ k = 1 ∨ k = -1) → a ∈ L false → lift p z n s k a ∈ L' b s := by
    rintro b s k a h0 rfl hk ha
    simp only [L', h0, ite_true, List.mem_flatMap]
    refine ⟨a, ha, ?_⟩
    rcases hk with rfl | rfl | rfl <;> simp
  have od : ∀ {b s} {a : El}, ¬ g → a ∈ L b → lift p z n s 0 a ∈ L' b s := by
    intro b s a h0 ha
    simp only [L', h0, ite_false]
    exact List.mem_map_of_mem ha
  refine ⟨.start, both.mono fun j ⟨d, w, h1, h2, R, _⟩ => ⟨d, w, h1, h2, R.state⟩, ?_, ρ, hρ, L', ?_, ?_⟩
  · filter_upwards [both] with j ⟨d, w, h1, h2, R, h3, h4⟩
    exact ⟨w, R.state, by dsimp only; rw [h3]; exact h4⟩
  · intro b s a ha
    by_cases h0 : g
    · simp only [L', h0, ite_true] at ha
      cases b with
      | false => simp at ha
      | true =>
        simp only [ite_true, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
        obtain ⟨a, ha, h1⟩ := ha
        have key : ∀ k : ℤ, (k = 0 ∨ k = 1 ∨ k = -1) → (lift p z n s k a).2 = ρ * dir s ∧ ElS p c z δ y n s (bd B true) (lift p z n s k a) := fun k hk =>
          ⟨congrArg (· * dir s) (hL false a ha).1, lift_ok H hh vT vN (hL false a ha).2 s hk (by
            simp only [bd, ite_true, Bool.false_eq_true, ite_false]
            have : |T - 1 + k * N| ≤ 10 := by
              rw [abs_le]
              rcases hk with rfl | rfl | rfl <;> rcases hT with rfl | rfl <;> rcases hN with rfl | rfl <;> constructor <;> norm_num
            omega)⟩
        rcases h1 with rfl | rfl | rfl
        · exact key 0 (.inl rfl)
        · exact key 1 (.inr (.inl rfl))
        · exact key (-1) (.inr (.inr rfl))
    · simp only [L', h0, ite_false, List.mem_map] at ha
      obtain ⟨a, ha, rfl⟩ := ha
      exact ⟨congrArg (· * dir s) (hL b a ha).1, lift_ok H hh vT vN (hL b a ha).2 s (.inl rfl) (by rw [hT1 h0]; simp)⟩
  · filter_upwards [both, hc, F] with j ⟨d, w, h1, h2, R, h3, h4⟩ h5 ⟨d', k1, k2, k3, k4, k5⟩ d'' w' k6 k7 v e hv
    cases h1.symm.trans k1
    cases h1.symm.trans k6
    obtain rfl : w = w' := Option.some.inj (R.state.symm.trans k7)
    have h5 := h5 d h1
    -- one place of the rim gives one element
    have main : ∀ (s : F14.Side) (q : ℕ) (x k : ℤ), d.disk.boundary[q]? = some v → (k = 0 ∨ k = 1 ∨ k = -1) → (¬ g → k = 0) →
        (q : ℤ) = targetAt (p.finite j z.1) n + dir s + dir s * x + k * rimLen (p.finite j z.1) n →
        ∃ a ∈ L' (decide (v ∈ d.eligible)) s, (e : ℤ) = a.1 j + a.2 * x := by
      intro s q x k hq hk hk0 hx
      obtain ⟨a, ha, hae⟩ := h5 q v e hq hv
      have he : (e : ℤ) = (lift p z n s k a).1 j + (lift p z n s k a).2 * x := by
        rw [hae, hx]; simp only [lift]; ring
      by_cases h0 : g
      · have hf := k2.2 h0
        have h6 : ¬ Older d v := fun h => by rw [h.1] at hf; cases hf
        rw [decide_eq_false h6] at ha
        refine ⟨_, fr h0 (decide_eq_true ?_) hk ha, he⟩
        rw [fresh_all n h1 hf]; exact List.mem_of_getElem? hq
      · have hf : d.fresh = false := by simpa using fun h => h0 (k2.1 h)
        have h6 : decide (Older d v) = decide (v ∈ d.eligible) := decide_eq_decide.2 (by simp [Older, hf])
        obtain rfl := hk0 h0
        exact ⟨_, od h0 (h6 ▸ ha), he⟩
    refine ⟨fun s q hq => ?_, fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨q', h6, h7⟩ := R.side s q v hq
      have hlen := (List.getElem?_eq_some_iff.1 hq).1
      have hlen' := (List.getElem?_eq_some_iff.1 h6).1
      have hlen'' : ((w.frame.sideList s).length : ℤ) = sideLen (p.finite j z.1) n 0 s := by rw [sideLen_eq R.state]
      have hRl := R.len
      have ex : ¬ g → (q' : ℤ) = pos (targetAt (p.finite j z.1) n) s q := by
        intro h0
        have h8 := k5 h0
        have nL : (0 : ℤ) ≤ sideLen (p.finite j z.1) n 0 .left := Int.natCast_nonneg _
        have nR : (0 : ℤ) ≤ sideLen (p.finite j z.1) n 0 .right := Int.natCast_nonneg _
        have hTL := R.target.1
        cases s <;> simp only [pos] at h7 ⊢ <;> omega
      simp only [pos_eq] at h7 ex
      by_cases h0 : g
      · rcases h7 with h7 | h7 | h7
        · exact main s q' q 0 h6 (.inl rfl) (fun _ => rfl) (by rw [h7]; ring)
        · exact main s q' q 1 h6 (.inr (.inl rfl)) (fun h => (h h0).elim) (by rw [h7]; ring)
        · exact main s q' q (-1) h6 (.inr (.inr rfl)) (fun h => (h h0).elim) (by rw [h7]; ring)
      · exact main s q' q 0 h6 (.inl rfl) (fun _ => rfl) (by rw [ex h0]; ring)
    · obtain ⟨q1, q2, q3⟩ := R.source
      have q4 : (((sourceAt (p.finite j z.1) n).toNat : ℕ) : ℤ) = sourceAt (p.finite j z.1) n := Int.toNat_of_nonneg q1
      have hlen : ((w.frame.sideList .left).length : ℤ) = sideLen (p.finite j z.1) n 0 .left := by rw [sideLen_eq R.state]
      rw [ha] at q3
      refine ⟨.left, ?_⟩
      rcases k4 with k4 | k4
      · exact main .left _ _ 0 q3 (.inl rfl) (fun _ => rfl) (by rw [q4, hlen]; simp only [dir]; omega)
      · refine main .left _ _ 1 q3 (.inr (.inl rfl)) (fun h0 => ?_) (by rw [q4, hlen]; simp only [dir]; omega)
        have := k5 h0
        have hTL := R.target.1
        have nR : (0 : ℤ) ≤ sideLen (p.finite j z.1) n 0 .right := Int.natCast_nonneg _
        omega
    · obtain ⟨q1, q2, q3⟩ := R.target
      have q4 : (((targetAt (p.finite j z.1) n).toNat : ℕ) : ℤ) = targetAt (p.finite j z.1) n := Int.toNat_of_nonneg q1
      rw [ha] at q3
      obtain ⟨a, ha, he⟩ := main .left _ (-1) 0 q3 (.inl rfl) (fun _ => rfl) (by rw [q4]; simp only [dir]; ring)
      exact ⟨.left, a, ha, by rw [he]; ring⟩

end CriticalFK.P1345
