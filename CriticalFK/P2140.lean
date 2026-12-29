import CriticalFK.P2140Cap
import CriticalFK.P2140Ready
import CriticalFK.P2140Sample
import CriticalFK.P2144Guide
import CriticalFK.P2139
import CriticalFK.P1771
import CriticalFK.P2140Place

/-! P2140: **`P2046.Gap3`**: the approximate labels of a guide do as well as the true labels. At almost every sample the entry is fresh in the limit, and then
the labels are not read (`fresh_follows`), or it continues a list; then the conditions `Mark` hold for large sizes (`Lay.mark`, `marks_of`), and the two
explorations give the same balls (`follows_old`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2140
open I01 P1856 P2046 P1153
open P1294 (RankedJump jumpSize)
open P1295 (nodePerim)
open P2144 (labs)

/-! ### The conditions on the labels in the limit -/

theorem inT_of {h : Table} {r : Row} (hr : r ∈ h) : InT h r.1 := ⟨r.2.1, r.2.2, hr⟩

/-- **A guide gives marks.** Here f are the labels of the entry, and `σ k` is the number of the label which is the k-th one on the rim. -/
theorem marks_of {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : Table} {g : Guide} {M : EntryMode} {T : S12.PrimaryInput}
    {pl : S12.Address → ℕ → Bool} {G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))} {W : S12.Address → S12.PrimaryNode}
    (H : Lay p ω h G W) (hW : ∀ a, T a = .inr (W a)) (h0 : M.1 = false) (hM : M.2.2.1 = labs (W [])) (hS : Shown h (normalMode M, normalTree M T, pl))
    (hG : Guided h g (normalMode M, normalTree M T, pl))
    (only : ∀ a i s, RankedJump (path (W a)) (life (W a)) i s → ∀ r, jumpSize (path (W a)) r = nodePerim (.inr (W (a ++ [i]))) → r = s) :
    Marks h W g.2.2 g.2.1.length (fun k => (transmitted (labs (W [])) k).getD 0) (fun k => ((g.2.1[k]?).map fun r : ℚ => (r : ℝ)).getD 1) (Often G) := by
  set f := labs (W []) with hf
  have h1 : (normalMode M).1 = false := (P1783.mode_normal M).trans h0
  have lab : ∀ k, (normalMode M).2.2.1 k = relabel (transmitted f) f k := fun k => by rw [P2144.mode_labels h0, hM]
  have back : ∀ {k r}, (normalMode M).2.2.1 k = .inr r → ∃ n, transmitted f k = some n ∧ f n = .inr r := fun {k r} hk => P1786.relabel_eq.1 ((lab k).symm.trans hk)
  have val : ∀ {n r}, f n = .inr r → valOf (W []) n = r := fun {n r} hn => by
    have hn : (W []).2.2.2.2.2.2.2.1 n = .inr r := hn
    unfold valOf; rw [hn]; rfl
  obtain ⟨s, b, E, β, g0⟩ := H.root
  have num : ∀ {n}, valOf (W []) n < 1 → ∃ l, transmitted f l = some n ∧ (normalMode M).2.2.1 l = .inr (valOf (W []) n) := fun {n} hn => by
    have e : f n = .inr (valOf (W []) n) := g0.inr n
    obtain ⟨l, hl⟩ := P2144.covers (f := f) (i := n) (by rw [e]; simpa [onRim] using hn)
    exact ⟨l, hl, by rw [lab, P2144.relabel_some hl, e]⟩
  -- the first labels
  have one : ∀ j < g.2.1.length, ∃ (y : ℚ) (n : ℕ), g.2.1[j]? = some y ∧ transmitted f j = some n ∧ (normalMode M).2.2.1 j = .inr (valOf (W []) n) ∧
      |valOf (W []) n - y| < g.2.2 ∧ g.2.2 < valOf (W []) n ∧ valOf (W []) n < 1 - g.2.2 := fun j hj => by
    have hy : g.2.1[j]? = some _ := List.getElem?_eq_getElem hj
    obtain ⟨r, r1, r2, r3, r4⟩ := hG.close h1 j _ hy
    obtain ⟨n, n1, n2⟩ := back r1
    obtain rfl := val n2
    exact ⟨_, n, hy, n1, r1, r2, r3, r4⟩
  have rim : ∀ a, InT h a → Often G a → ∀ {l n}, transmitted f l = some n → (onRim (labelsOf (normalTree M T a) l) = true ↔ valOf (W a) n < 1) := fun a ha ho l n hl => by
    obtain ⟨s, b, E, β, g1⟩ := H.node a ha ho
    rw [P2144.tree_labels h0 (old_of H hW ho) (hW a) (by rw [hM]; exact hl)]
    have e : labs (W a) n = .inr (valOf (W a) n) := g1.inr n
    rw [e]; simp [onRim]
  have old : ∀ a, Often G a → Old (normalTree M T) a := fun a ho => (P2144.old_normal a).2 (old_of H hW ho)
  have per : ∀ a, nodePerim (normalTree M T a) = nodePerim (.inr (W a)) := fun a => by rw [P2141.perim_normal, hW]
  have tol : (0 : ℝ) < g.2.2 := by exact_mod_cast hG.tol
  refine ⟨tol, fun j hj => ?_, fun j hj => ?_, fun j hj m hm hv => ?_, fun a ha ho j hj m hv hd => ?_, fun a ha ho => ?_, fun a i ha ho => ?_⟩
  · obtain ⟨y, n, h1, h2, -, h3⟩ := one j hj
    simp only [h1, h2, Option.map_some, Option.getD_some]; exact h3
  · obtain ⟨y, n, h2, -⟩ := one j hj
    obtain ⟨l, l', r, t, h3, h4, h5, h6⟩ := hG.between h1 j y h2
    obtain ⟨n, n1, n2⟩ := back h3
    obtain ⟨n', n3, n4⟩ := back h4
    obtain ⟨u, u1, u2⟩ := P2144.on_rim n3
    refine ⟨n, n', ?_⟩
    simp only [h2, Option.map_some, Option.getD_some, val n2, val n4]
    refine ⟨h5, h6, ?_⟩
    rw [n4] at u1; cases u1; exact u2
  · obtain ⟨y, n, -, h2, -⟩ := one j hj
    simp only [h2, Option.getD_some] at hm ⊢
    obtain ⟨l, l1, -⟩ := num hv
    have q1 := (P599.transmitted_eq_some f j n).1 h2
    have q2 := (P599.transmitted_eq_some f l m).1 l1
    refine ⟨l, ?_, by simp only [l1, Option.getD_some]⟩
    have e : onRim (f m) = true := q2.1
    have c1 : ((List.range m).filter fun l => onRim (f l)).length = l := q2.2
    have c2 : ((List.range n).filter fun l => onRim (f l)).length = j := q1.2
    have c3 : ((List.range (m + 1)).filter fun l => onRim (f l)).length = l + 1 := by
      rw [List.range_succ, List.filter_append, List.length_append, c1]; simp [e]
    have c4 : ((List.range (m + 1)).filter fun l => onRim (f l)).length ≤ ((List.range n).filter fun l => onRim (f l)).length :=
      ((List.range_sublist.2 (Nat.succ_le_of_lt hm)).filter _).length_le
    omega
  · obtain ⟨w, Bs, hr⟩ := ha
    obtain ⟨y, n, -, h2, h3, -⟩ := one j hj
    simp only [h2, Option.getD_some] at hd ⊢
    obtain ⟨l, l1, l2⟩ := num hv
    have := hG.apart h1 _ hr (old a ho) j hj l _ _ h3 l2 hd
    rw [← rim a ⟨w, Bs, hr⟩ ho h2, ← rim a ⟨w, Bs, hr⟩ ho l1]
    exact Bool.eq_iff_iff.1 this
  · obtain ⟨w, Bs, hr⟩ := ha
    obtain ⟨j, hj, h2⟩ := hG.seen h1 _ hr (old a ho)
    obtain ⟨y, n, -, h3, -⟩ := one j hj
    refine ⟨j, hj, ?_⟩
    simp only [h3, Option.getD_some]
    exact (rim a ⟨w, Bs, hr⟩ ho h3).1 h2
  · obtain ⟨w, Bs, hr⟩ := ha
    obtain ⟨w', Bs', hr'⟩ := hS.closed a i ⟨w, Bs, hr⟩
    have h2 : 0 < nodePerim (normalTree M T (a ++ [i])) := hS.nodes _ hr
    obtain ⟨q, ⟨s, s1, s2⟩, h3⟩ := hG.room h1 _ hr' (old a ho) i ⟨w, Bs, hr⟩
    dsimp only at s1 h3
    rw [(P2144.path_normal a).1, (P2144.path_normal a).2, hW] at s1
    rw [(P2144.path_normal a).1, hW] at h3
    rw [per] at h2 h3
    exact ⟨h2, s, q, s2, only a i s s1, h3⟩

/-! ### Fresh entries -/

theorem mode_fresh {k : ℕ} {x : FiniteSample k} {d : FanCaller (ST1.representative x.1.1)} (hf : d.fresh = true) :
    callerMode x d = (true, (d.positive, callerDirection x d), freshMode.2.2) := by
  unfold callerMode; rw [ite_eq_left hf]

/-- The sign bits of a fresh entry are its own. -/
theorem sign_fresh {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m) {b : Fin c.blocks} {i : ℕ} {d}
    (hd : cutEntry c x P m (some b) i = some d) (hf : d.fresh = true) :
    (cutSign c x P m (some b) i).getD (callerMode x.2.1 d).2.1 = (callerMode x.2.1 d).2.1 := by
  by_cases hT : P560.TermIndex c (some b) i
  · obtain ⟨i', n, t, -, hread⟩ := P1694.read_both hR hT
    obtain ⟨h1, h2⟩ := hread x P m
    rw [h1] at hd
    obtain ⟨ca, z, h3, -, h4⟩ := entry_cases hd
    rcases h4 with ⟨rfl, -⟩ | rfl
    · have h5 : terminalSign x (P1696.piece c x P m i' (.terminal n t)) = some (d.positive, callerDirection x.2.1 d) := by
        change (mosaicCaller x n).map _ = _
        rw [h3]; rfl
      rw [h2, h5, mode_fresh hf]; rfl
    · cases hf
  · rw [(P1693.block_entry hR b (not_lt.1 hT)).2]; rfl

/-- An entry whose mode has the first bits of the fresh mode M. -/
theorem fresh_bits {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m) {b : Fin c.blocks} {i : ℕ} {d}
    (hd : cutEntry c x P m (some b) i = some d) {M : EntryMode} (h0 : M.1 = true) (h1 : ((finiteChartCut c x P m).2.1 (some b) i).1 = M.1)
    (h2 : ((finiteChartCut c x P m).2.1 (some b) i).2.1 = M.2.1) : d.fresh = true ∧ (callerMode x.2.1 d).2.1 = M.2.1 := by
  simp only [finiteChartCut, hd, Option.map_some, Option.getD_some, signedMode] at h1 h2
  have hf : d.fresh = true := by
    by_contra hf
    rw [Bool.not_eq_true] at hf
    rw [h0] at h1
    simp [callerMode, hf] at h1
  rw [sign_fresh hR hd hf] at h2
  exact ⟨hf, h2⟩

/-- **`P2046.Gap3`: approximate labels do as well.** No hypotheses. -/
theorem Gap3_of : CriticalFK.P2046.Gap3 := by
  intro hB C e h g
  have hB' := hB
  obtain ⟨h1, h3, -⟩ := hB'
  have hp := P599.marked_of_surface C.kind C.x C.blocks.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hgood⟩ := P1469.good_set h1 h3 hp
  have all : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, P1469.Strong C.c C.x.primary.scale (fun j => C.x.primary.finite j s.1)
      (C.x.primary.limit s.1).tree s.2 ∧ (∀ a v, (C.x.primary.limit s.1).tree a = .inr v → P1772.Route (path v) (life v)) ∧
      P1471.Spot C.x.primary s.1 ∧ P1771.Known (C.x.primary.limit s.1).tree ∧ P1697.Typ C.x.primary s.1 ∧
      ∀ t, P2144.Fair (P1691.side (C.x.primary.limit s.1).tree t) := by
    refine (ae_allCharts C.x.primary C.c _).2 fun bound => ?_
    have hS : MeasurableSet (stableChartEvent C.x.primary C.c bound) := measurableSet_setOfPred.2
      (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable C.x.primary C.c bound j (X.finite j)))
    have up : ∀ {q : C.Ω → Prop}, (∀ᵐ ω ∂C.x.primary.law, q ω) → ∀ᵐ z ∂limitChartMeasure C.x.primary C.c bound, q z.1 :=
      fun h => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
    filter_upwards [P1469.whole_ae h1 h3 hp C.sep hg hgood bound, up (P1772.nodes_route h1 h3 hp), up (P1471.spot_ae h1 h3 hp), up (P1771.known_ae h1 h3 hp),
      up (P964.base_ae X), up X.conv, up (P964.keyed_ae h1 h3 X), up (P2144.fair_ae h1 h3 hp), ae_restrict_mem hS] with s a1 a2 a3 a4 a5 a6 a7 a8 hs
    obtain ⟨w, hw⟩ := a1 hs
    exact ⟨hw.strong hg X.scale, a2, a3, a4.1, ⟨a5, a6, a7⟩, a8⟩
  filter_upwards [all, P1772.cut_limit h1 h3 C.blocks C.sep, P2141.rope_ae h1 h3 C, ready_ae hB C e h, fit_ae C, bit_ae hB C, P2139.visits_ae C]
    with s ⟨a1, a2, a3, a4, a5, a6⟩ hcut hR hready hfit hbit hvis hS hG
  set M := (C.L.cut C.c s).2.1 (some C.b) e with hMd
  set T := (C.L.cut C.c s).2.2 (some C.b) e with hTd
  have hS' : Shown h (normalMode M, normalTree M T, (Case.look C e s).2.2) := hS
  have hG' : Guided h g (normalMode M, normalTree M T, (Case.look C e s).2.2) := hG
  have hnear : ∀ᶠ j in atTop, ∀ d, entryOf (C.scene j s) e = some d → (P1190.EntryGeometry (C.scene j s).real.sample.2.1 d ∧ (d.fresh = false → P1190.InheritedClear d)) ∧
      P1589.Good (C.scene j s).real.sample.2.1 d ∧ P2141.Ready (C.scene j s).real.sample.2.1 h d := by
    filter_upwards [hfit, hready hS] with j j1 j2 d hd
    obtain ⟨r1, r2⟩ := j2 d hd
    have hq := (disk_of_entry (hbit j) j1.2 hd).1
    exact ⟨P2139.block_entry (hbit j) j1.2 hd r2, ⟨hq.1, hq.2⟩, r1⟩
  cases h0 : M.1 with
  | true =>
    -- the entry is fresh
    have hs := hG'.sign
    have hn : normalMode M = M := by unfold normalMode; rw [ite_eq_left h0]
    rw [show (normalMode M, normalTree M T, (Case.look C e s).2.2).1 = M from hn, ite_eq_left h0] at hs
    have hc : Continuous fun A : ChartCut C.c => ((A.2.1 (some C.b) e).1, (A.2.1 (some C.b) e).2.1) := by fun_prop
    have h2 := (hc.tendsto _).comp hcut
    filter_upwards [h2 (IsOpen.mem_nhds (isOpen_discrete {(M.1, M.2.1)}) rfl), hfit] with j j1 j2 d hd _ J _ t B
    have hd' : cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e = some d := hd
    have j1 : ((finiteChartCut C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2).2.1 (some C.b) e).1 = M.1 ∧
        ((finiteChartCut C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2).2.1 (some C.b) e).2.1 = M.2.1 := Prod.ext_iff.1 j1
    obtain ⟨hf, k2⟩ := fresh_bits j2.2 hd' h0 j1.1 j1.2
    refine follows_fresh J _ ?_ (by rw [mode_fresh hf]) ?_ h t B
    · change g.1.1 = true; rw [hs]
    · change g.1.2 = _; rw [hs]; exact k2.symm
  | false =>
    have S : P2143.Sample C.x.primary s.1 := ⟨a3, a1.fine, a1.proper, ⟨a1.track.scale, a1.track.node, a1.track.ring⟩, a1.track.place, a2⟩
    obtain ⟨w0, Bs0, hr0⟩ := hS'.root
    have hroot : T [] ≠ .inl () := fun h => by
      have h2 := hS'.nodes _ hr0
      dsimp only at h2
      rw [P2141.perim_normal, h] at h2
      exact lt_irrefl _ h2
    obtain ⟨L, q, θ, Q, hL⟩ := placed_at C e s a1 hR hcut hroot
    have hex : ∀ a, ∃ w, T a = .inr w := fun a => by
      obtain ⟨v, hv⟩ := P1160.present_all S.spot.fine.good (L a)
      obtain ⟨-, w, hw, -⟩ := Q.node a v hv
      exact ⟨w, hw⟩
    choose W hW using hex
    have hpos : ∀ a, InT h a → 0 < nodePerim (.inr (W a)) := fun a ⟨w, Bs, hr⟩ => by
      have h2 := hS'.nodes _ hr
      dsimp only at h2
      rwa [P2141.perim_normal, hW] at h2
    have hold := old_ev (x := C.x) (b := C.b) (i := e) hcut h0
    have H := lay_of (i := e) S a5 (fun t => (a6 t).neat) (fun a v hv t ht => P2144.low a4.proper hv t ht) hR hcut h0 Q hL hW hpos ⟨w0, Bs0, hr0⟩ (by
      filter_upwards [hnear, hold] with j j1 ⟨d', j2, j3⟩ d hd
      obtain rfl : d = d' := Option.some.inj (hd.symm.trans j2)
      obtain ⟨⟨k1, k2⟩, k3, k4⟩ := j1 d hd
      exact ⟨k3, (k1.inherited j3).1, j3, (k2 j3).1, ⟨w0, Bs0, hr0⟩, fun a i ⟨w, Bs, hr⟩ => hS'.closed a i ⟨w, Bs, hr⟩, fun a i w Bs c hr hc => by
        obtain ⟨l, ev, q1, q2, -, q3⟩ := k4.kid a i w Bs c hr hc
        exact ⟨l, ev, q1, q2, q3⟩⟩)
    have hm := marks_of H hW h0 (mode_first S.seq.scale hcut h0 (hW [])) hS' hG' fun a i t ht r hr => only_birth S Q (hW a) ht (by
      change _ = nodePerim (T (a ++ [i])); rw [hW]; exact hr)
    have hs := hG'.sign
    rw [ite_eq_right (by rw [show (normalMode M, normalTree M T, (Case.look C e s).2.2).1.1 = M.1 from P1783.mode_normal M, h0]; exact Bool.false_ne_true)] at hs
    filter_upwards [H.mark hm, hnear, hold] with j j1 j2 ⟨d', j3, j4⟩ d hd hp0 J hJ t B
    obtain rfl : d = d' := Option.some.inj (hd.symm.trans j3)
    obtain ⟨⟨k1, k2⟩, -⟩ := j2 d hd
    have Mk := j1 d hd
    refine follows_old k1 (hvis j) (k2 j4) hp0 hJ (m := modeOf g) (by change g.1.1 = false; rw [hs]) (fun l _ => rfl) (fun l hl => ?_) Mk.aim Mk.table t B
    change P1193.slotOf _ (.inr (((g.2.1[l]?).map fun r : ℚ => (r : ℝ)).getD 1)) = _
    rw [List.getElem?_eq_none hl]
    exact P1589.slot_one _

end CriticalFK.P2140
#check (CriticalFK.P2140.Gap3_of : CriticalFK.P2046.Gap3)
#print axioms CriticalFK.P2140.Gap3_of
