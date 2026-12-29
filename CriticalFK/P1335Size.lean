import CriticalFK.P1335Read
import CriticalFK.P1189Sizes

/-! P1335: the rings of the slices are long, have thin levels, and one mark cuts one place of one ring. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

/-- The ring of a request exists for this rank and exceeds the threshold. -/
def Rings (x : PalmSample) (P : ℝ) (r : MosaicRequest) (k : ℕ) : Prop :=
  (∃ t u, r = .central t u) ∨ (∀ t u, r ≠ .central t u) ∧ ∃ e ∈ mosaicTrace x r.address, ∃ side, e.step = .face side (ringRuns x P r k) ∧
    0 < P1343.cut r ∧ (P1343.cut r : ℝ) * P < max (ringRuns x P r k).length (ringRuns x P r k).sum

theorem rings_of {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hc : r.isChunk = true)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) : Rings x P r (m.2[i]?.getD 0) := by
  by_cases h : ∃ t u, r = .central t u
  · exact .inl h
  · push Not at h
    obtain ⟨e, side, H⟩ := exposed_of hc h hv
    exact .inr ⟨h, e, List.mem_of_getElem? H.read, side, H.step, H.large⟩

theorem ringSize_ring {x : PalmSample} {P : ℝ} {r : MosaicRequest} {k : ℕ} (h : ∀ t u, r ≠ .central t u) :
    ringSize x P r k = (ringRuns x P r k).length := by
  cases r <;> first | rfl | exact absurd rfl (h _ _)

theorem disc_ring {x : PalmSample} {P : ℝ} {r : MosaicRequest} {k o : ℕ} (h : ∀ t u, r ≠ .central t u) :
    disc x P r k o = (((ringRuns x P r k).take o).sum : ℤ) - o := by
  cases r <;> first | rfl | exact absurd rfl (h _ _)

theorem Rings.thin {x : PalmSample} {P d : ℝ} {r : MosaicRequest} {k : ℕ} (h : Rings x P r k) (ht : Thin d x) (c : ℤ) :
    (((Finset.range (ringSize x P r k + 1)).filter fun o => disc x P r k o = c).card : ℝ) < d := by
  rcases h with ⟨t, u, rfl⟩ | ⟨hne, e, he, side, hs, -⟩
  · exact ht.1 c
  · simp only [ringSize_ring hne, disc_ring hne]
    exact ht.2 _ e he side _ hs c

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- A long ring of a caller is long on both sides. -/
theorem both_long (g : P1189.Tame p ω) (n : S12.Address) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j in atTop, ∀ e ∈ mosaicTrace (p.finite j ω) n, ∀ side runs, e.step = .face side runs →
      κ * p.scale j < max runs.length runs.sum → κ / 2 * p.scale j ≤ runs.length ∧ κ / 2 * p.scale j ≤ runs.sum := by
  obtain ⟨S, hS⟩ := g.follow n
  filter_upwards [hS, (eventually_all_finset S).mpr fun a _ => g.ring a (κ / 2) (half_pos hκ)] with j h1 h2 e he side runs hs hl
  cases hc : mosaicCaller (p.finite j ω) n with
  | none => simp [mosaicTrace, hc] at he
  | some c =>
    obtain ⟨a, ha, hac⟩ := h1 c hc
    have he' : e ∈ requestTrace (p.finite j ω) a := by
      simp only [mosaicTrace, hc, Option.map_some, Option.getD_some] at he
      simpa only [requestTrace, hac, Option.map_some, Option.getD_some] using he
    have h3 := abs_lt.1 (h2 a ha e he' side runs hs)
    have hl' : κ * p.scale j < max ((runs.length : ℕ) : ℝ) ((runs.sum : ℕ) : ℝ) := by
      first | exact hl | (rw [← Nat.cast_max]; exact hl)
    rcases lt_max_iff.1 hl' with h | h <;> constructor <;> nlinarith [h3.1, h3.2, g.scale]

theorem size_ev (g : P1189.Tame p ω) (r : MosaicRequest) (h0 : (∀ t u, r ≠ .central t u) → 0 < P1343.cut r) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ k, Rings (p.finite j ω) (p.scale j) r k → η * p.scale j ≤ ringSize (p.finite j ω) (p.scale j) r k := by
  by_cases h : ∃ t u, r = .central t u
  · obtain ⟨t, u, rfl⟩ := h
    refine ⟨(p.limit ω).perimeter [] / 2, half_pos g.len, ?_⟩
    filter_upwards [g.blue.eventually_const_lt (half_lt_self g.len), g.scale.eventually_gt_atTop 0] with j h1 h2 k _
    exact ((lt_div_iff₀ h2).1 h1).le
  · push Not at h
    have hκ : (0:ℝ) < P1343.cut r := by exact_mod_cast h0 h
    refine ⟨P1343.cut r / 2, half_pos hκ, ?_⟩
    filter_upwards [both_long g r.address hκ] with j h1 k hk
    rcases hk with ⟨t, u, rfl⟩ | ⟨-, e, he, side, hs, -, hl⟩
    · exact absurd rfl (h t u)
    · rw [ringSize_ring h]; exact (h1 e he side _ hs hl).1

/-- One mark is read in one way. -/
theorem mark_reading {q : MosaicRequests} {m : MosaicMarks} (hm : MarksSeparate q m) {i i' : ℕ} {r r' : MosaicRequest} (hr : q[i]? = some r)
    (hr' : q[i']? = some r') {lo hi lo' hi' : ℚ} {k : ℕ} (hc : r.isChunk = true) (hc' : r'.isChunk = true)
    (ht : MosaicTime.mark lo hi k ∈ r.times) (ht' : MosaicTime.mark lo' hi' k ∈ r'.times) (x : PalmSample) (P : ℝ) :
    reading x P m i r (.mark lo hi k) = reading x P m i' r' (.mark lo' hi' k) := by
  obtain ⟨rfl, rfl, h⟩ := hm i i' r r' hr hr' lo hi lo' hi' k ht ht'
  cases r <;> simp [MosaicRequest.times, MosaicRequest.isChunk] at ht hc <;>
    cases r' <;> simp [MosaicRequest.times, MosaicRequest.isChunk, markAxis] at ht' hc' h
  · obtain ⟨rfl, rfl, h⟩ := h
    unfold reading cutAt
    rw [h]; rfl
  · rfl

theorem mem_times {r : MosaicRequest} {t : MosaicTime} {k : ℕ} (h : t = (cuts r).1 ∨ t = (cuts r).2) (hk : markOf t = some k) :
    ∃ lo hi, t = .mark lo hi k ∧ MosaicTime.mark lo hi k ∈ r.times := by
  cases t <;> simp [markOf] at hk
  subst hk
  refine ⟨_, _, rfl, ?_⟩
  cases r <;> simp_all [cuts, MosaicRequest.times]

/-- A cut which is not at the mark `k` does not see its seed. -/
theorem reading_unread (x : PalmSample) (P : ℝ) (u : Seeds) (l : List ℕ) (k : ℕ) (s : ℝ) (i : ℕ) (r : MosaicRequest) (t : MosaicTime)
    (h : markOf t ≠ some k) : reading x P (Function.update u (4, [], k) s, l) i r t = reading x P (u, l) i r t := by
  have e : mosaicTime (Function.update u (4, [], k) s, l) t = mosaicTime (u, l) t :=
    P1681.time_unread (k := k) (fun q hq => by simp [Function.update_of_ne hq]) l
      (fun lo hi h' => h (by rw [h']; rfl))
  unfold reading cutAt
  rw [e]

end CriticalFK.P1335
