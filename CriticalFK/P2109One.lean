import CriticalFK.P2109Ring
import CriticalFK.P2109Child

/-! P2109, one sample: every point of the slot `l` of the disk inside of a ring of the root caller lies beside a label of the frontier after the step (`kid_one`). -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal
namespace CriticalFK.P2109
open I01 P1491 S48 S03 S08 P2011

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- `P2064.term_dart` with the small flags of the frame. -/
theorem term_flags {Φ : FanSpace T Z} {X : P660.Extra Z} {zz : Bool → Z} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {x : PalmSample} {w : P191.CutCode × (Bool → Seeds)} {η : ℝ}
    {H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere} (h : P660.Term Φ X zz E (x, w) η H) (red : Bool)
    (hp : 0 < (codeDisk w.1 red).1) {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : finiteCaller x (sideAddress red []) = some c)
    {D : S08.Filling} {r : DiskDart D.2 ≃ DiskDart c.disk.filling.2} (hr : S48.IsReroot D c.disk.filling c.sourceIndex r) :
    ∃ (F : Frame (codeDisk w.1 red)) (c' : FanCaller (ST1.representative F.cap.sample.1)) (r' : DiskDart D.2 ≃ DiskDart c'.disk.filling.2) (d : ℕ) (ε : ℝ),
      capFan F.cap (w.2 red) [] = some c' ∧ c'.disk = F.cap.interior ∧ P656.CallerValid (x := seeded F.cap (w.2 red)) c' ∧ (codeDisk w.1 red).1 = D.1 ∧
      S48.IsReroot D c'.disk.filling c'.sourceIndex r' ∧ callerSplit x.2.1 c = callerSplit (seeded F.cap (w.2 red)) c' ∧
      callerSteps x.2.1 c = callerSteps (seeded F.cap (w.2 red)) c' ∧ 1 / η ≤ d ∧ 0 < ε ∧ ε ≤ η ∧ FlagsNear ε ∅ F ∧
      X d ε (codeDisk w.1 red, w.2 red) F (zz red) ∧
      ∀ a, ∀ p ∈ tutteSideTrace _ (c.disk.dart (r a)), ∃ q ∈ P1172.sideCell _ (c'.disk.dart (r' a)), ∃ p',
        dist (H p) (E red p') < 3 * η ∧ dist p' (F.place q) < 2 * η := by
  obtain ⟨b, lo, e, F, hcut, hL, hF, hB⟩ := h
  obtain ⟨hJ, d, hd, ε, hε0, hε, hS, hC, hX⟩ := hF red
  obtain ⟨J, hJ', hL'⟩ := hL red hp
  obtain rfl : J = (F red).cap := Option.some.inj (hJ'.symm.trans hJ)
  have h1 : capFan (F red).cap (w.2 red) [] = some (freshCaller (seeded (F red).cap (w.2 red)) (F red).cap.interior true) := rfl
  obtain ⟨c₁, h2, -, ⟨⟨hf, hd'⟩, hs, -, -, hsp, hst, -, -⟩, -⟩ := hL' [] _ h1 hp
  obtain rfl : c₁ = c := Option.some.inj (h2.symm.trans hc)
  set c' := freshCaller (seeded (F red).cap (w.2 red)) (F red).cap.interior true with hc'
  obtain ⟨r', hr', hrr⟩ := P2064.reroot_cast hf hr
  have hinj : Function.Injective c'.disk.dart := (F red).cap.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)
  refine ⟨F red, c', r', d, ε, h1, rfl, P656.fresh_valid _ hinj true, hr'.1.symm, by rw [← hs]; exact hr', hsp, hst, hd, hε0, hε, hS.2.1, hX, fun a p hpa => ?_⟩
  obtain ⟨δ, h3, h4⟩ := hd' (r a)
  rw [← hrr a] at h4
  obtain ⟨v, hv, p', hp', q, hq⟩ := hB.2 red _ _ δ h3 h4
  obtain ⟨q', hq', h5⟩ := P1172.near_trace P481.CapSphere_of hε0 hS.2.1 (d := c'.disk.dart (r' a)) ⟨r' a, rfl⟩ hp'
  obtain ⟨u, q₁, rfl, ρ, ρ', hρ⟩ := P660.trace_touch _ hv hpa
  refine ⟨q', hq', (F red).place p', ?_, h5.trans_le (by linarith)⟩
  have h6 := hB.1 u q₁ ρ
  have h7 := hB.1 v ρ' q
  rw [← hρ] at h7
  have := dist_triangle4 (H (ST1.flagInclusion _ u q₁)) (H (ST1.flagInclusion _ u ρ)) (H (ST1.flagInclusion _ v q)) (E red ((F red).place p'))
  linarith

/-- The numbers of a slot `l` of a disk of perimeter `C` in a ring with these runs: its rank `S`, the rank `r` of the outer base, the slot `m` of the survivor. -/
def Numbers (s : F14.Side) (runs : List ℕ) (C l S r m : ℕ) : Prop :=
  l = (C - S) % C ∧ S < C ∧ r < runs.length ∧ m + 1 = max r 2 ∧ m + 1 < runs.length ∧
    ((P490.ord s runs).take r).sum ≤ S ∧ S < ((P490.ord s runs).take (r + 1)).sum

/-- **One sample.** -/
theorem kid_one {Φ : FanSpace T Z} {zz : Bool → Z} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {x : PalmSample} {w : P191.CutCode × (Bool → Seeds)} {η : ℝ}
    {H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere} (h : P660.Term Φ (Both Φ) zz E (x, w) η H) (hη : 0 < η) (red : Bool)
    (hp : 0 < (codeDisk w.1 red).1) {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : finiteCaller x (sideAddress red []) = some c) {n : ℕ} (hn : (n : ℝ) < 1 / η)
    {σ : ℕ} {ev} (hev : (callerTrace x.2.1 c)[σ]? = some ev) {s : F14.Side} {runs : List ℕ} (hs : ev.step = .face s runs) (hk : 3 ≤ runs.length)
    (hm : 3 ≤ P1172.modulus Φ (zz red) [] n * c.disk.filling.1)
    (ht : ((σ + 1 : ℕ) : ℝ) ≤ ((Φ.path (zz red) []).1.toReal - η) * F05.peelingTime c.disk.filling.1) :
    ∃ y₀ y : SideLengths, beforeLengths (callerSplit x.2.1 c) (asSequence (callerSteps x.2.1 c)) σ = some y₀ ∧ y.get s + 2 = y₀.get s + runs.length ∧
      ∀ l < ev.child.filling.1, ∀ p ∈ ev.child.slotTrace l, ∃ S r m : ℕ, Numbers s runs ev.child.filling.1 l S r m ∧
        ∃ (t : ℝ≥0) (post : Bool) (h' : ℝ), (t : ℝ≥0∞) < (Φ.path (zz red) []).1 ∧ (post = false → 0 < t) ∧ 0 ≤ h' ∧
          h' ≤ S09.stateHeight (Φ.path (zz red) []) (S08.continuumSide s) t post ∧ |((σ + 1 : ℕ) : ℝ) / F05.peelingTime c.disk.filling.1 - t| < η ∧
          |(newHeight s runs y m : ℝ) / c.disk.filling.1 - h'| < η ∧
          |(y.get s : ℝ) / c.disk.filling.1 - S09.stateHeight (Φ.path (zz red) []) (S08.continuumSide s) t post| < η ∧
          ∃ p₁, dist (H p) (E red p₁) < 3 * η ∧
            dist p₁ (OnePoint.some (S09.Bstate (T.branch (Φ.node (zz red) [])) (S08.continuumSide s) t post h')) < 7 * η + 1 / ((n : ℝ) + 1) := by
  have hcv := P1350.finite_valid _ _ hc
  obtain ⟨D, r, hr⟩ := P480.rer_exists c.sourceIndex c.disk.filling
  have hr : S48.IsReroot D c.disk.filling c.sourceIndex r := hr
  obtain ⟨F, c', r', d, ε, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, ⟨a12, a13⟩, a14⟩ := term_flags h red hp hc hr
  obtain ⟨ev', b1, b2, b3, b4⟩ := child_partner hcv a3 hr a5 a6 a7 hev
  obtain ⟨z, c1, c2, c3, c4, -, P, ρ, -, -, -, c5⟩ := state_piece a3 a5 b1
  have hx : P872.Exact z.disk := c4 (by rw [a2]; exact P1172.interior_exact F.exact)
  rw [hs] at b2
  have hd : 0 < d := by
    have : (0:ℝ) < d := (by positivity : 0 < 1 / η).trans_le a8
    exact_mod_cast this
  have hK : c'.disk.filling.1 = c.disk.filling.1 := a5.1.symm.trans hr.1
  -- the short slices
  obtain ⟨c'', f1, f2⟩ := a12 [] (by simpa using hd) (by simp) n (hn.trans_le (one_div_le_one_div_of_le a9 a10))
  obtain rfl : c'' = c' := Option.some.inj (f1.symm.trans a1)
  rw [hK] at f2
  -- the labels
  obtain ⟨c''', g1, g2⟩ := labelFine_mono (d := d) a10 hp a13
  obtain rfl : c''' = c'' := Option.some.inj (g1.symm.trans a1)
  have hK' : ((codeDisk w.1 red).1 : ℝ) = c.disk.filling.1 := by exact_mod_cast a4.trans hr.1
  have hsub : range z.disk.dart ⊆ range F.cap.interior.dart := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := ρ.surjective a
    rw [← c5, ← a2]; exact ⟨_, rfl⟩
  have hlen := c2.2.2.2.1
  rw [b2] at hlen
  refine ⟨z.frame.lengths, ev'.after.frame.lengths, ?_, ?_, fun l hl p hpl => ?_⟩
  · rw [P488.before_word _ _ (by simpa [callerSteps] using (List.getElem?_eq_some_iff.1 hev).1.le), a6, a7]; exact c3
  · unfold lengthStep at hlen
    dsimp only at hlen
    split_ifs at hlen with h3
    rw [← Option.some.inj hlen]
    cases s <;> simp [SideLengths.set, SideLengths.get] at h3 ⊢ <;> omega
  obtain ⟨β, b, b', d1, d2, d3, d4⟩ := b4 l hl
  rw [P1487.slotTrace_some d1, d2] at hpl
  obtain ⟨q, hq, p₁, e1, e2⟩ := a14 β p hpl
  obtain ⟨b₁, b₂, u, u', m, S, r₀, lo, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := ring_pair hx c2 b2 hk (l := l) (by omega)
  obtain rfl : b' = b₁ := Option.some.inj (d3.symm.trans k1)
  obtain ⟨o1, o2, -⟩ := new_occ hx c2 b2 (by omega) k11 k4
  obtain ⟨t, post, h', t1, t2, t3, t4, t5, t6, t7, t8⟩ := g2 (σ + 1) ev'.after ⟨s, newHeight s runs ev'.after.frame.lengths m⟩ (P1172.state_succ b1)
    (by dsimp only; rw [hK']; exact ht) o1
  dsimp only at t4 t5 t6 t7 t8
  rw [hK'] at t5 t6 t7
  refine ⟨S, r₀, m, ⟨by rw [b3]; exact k7, by omega, k9, k10, k11, k12, k13⟩, t, post, h', t1, t2, t3, t4, t5, t6, t7, p₁, e1, ?_⟩
  -- points of a side beside the flag of its triangle
  have near : ∀ v, InRing (seeded F.cap (w.2 red)) z ev' lo (lo + 3) v → ∃ q' ∈ P1172.sideCell (ST1.representative F.cap.sample.1) (.inl v),
      dist (F.place (sideOrigin (ST1.representative F.cap.sample.1) (.inr (triangleOf _ v)))) (F.place q') < 2 * ε := fun v hv => by
    obtain ⟨γ, hγ⟩ := hsub hv.1
    exact P1172.near_flag P481.CapSphere_of a9 a11 hγ ((P70.triangleOf_seam _ _).trans (P70.triangleOf_triangleFlag _ _)) _
  obtain ⟨q₁, l1, l2⟩ := near u k3
  obtain ⟨q₂, l3, l4⟩ := near u' k6
  have inside : ∀ v, InRing (seeded F.cap (w.2 red)) z ev' lo (lo + 3) v → ∀ q' ∈ P1172.sideCell (ST1.representative F.cap.sample.1) (.inl v),
      F.place q' ∈ F.place '' ⋃ d ∈ P1172.ringSides (seeded F.cap (w.2 red)) c''' σ lo (lo + 3), P1172.sideCell _ d := fun v hv q' hq' => by
    obtain ⟨-, i, i1, i2, i3⟩ := hv
    exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨.inl v, ⟨z, ev', c1, b1, i, i1, i2, v, i3, rfl⟩, hq'⟩)
  have l5 := f2 _ (.ring σ lo (lo + 3) (by push_cast; linarith)) _ (inside u k3 q₁ l1) _ (inside u' k6 q₂ l3)
  rw [← d4, k2] at hq
  have hq : q = sideOrigin (ST1.representative F.cap.sample.1) (.inr (triangleOf _ u)) := hq
  rw [hq] at e2
  have l6 := t8 _ o2 (sideOrigin (ST1.representative F.cap.sample.1) (.inr (triangleOf _ u'))) (by rw [k5]; exact mem_singleton _)
  rw [dist_comm] at l4
  have l7 := dist_triangle4 p₁ (F.place (sideOrigin _ (.inr (triangleOf _ u)))) (F.place q₁) (F.place q₂)
  have l8 := dist_triangle4 p₁ (F.place q₂) (F.place (sideOrigin _ (.inr (triangleOf _ u'))))
    (OnePoint.some (S09.Bstate (T.branch (Φ.node (zz red) [])) (S08.continuumSide s) t post h'))
  linarith
end CriticalFK.P2109
