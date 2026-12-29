import CriticalFK.P980Data
import CriticalFK.P972

/-! A raw child carrying the redirected boundary mark is the geometric fork. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P980
open S05 S07 P933

theorem continuation_of {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (R : CrossingChild c a u w t)
    (H : ForkSetup z c a u w)
    (hl : R.ch.chart (childDisk c a u w t R.ch).2 = (redirectDisk z a u w).2)
    (hp : (childDisk c a u w t R.ch).2 =
      primePreimage R.ch.chart (redirectDisk z a u w).2) :
    Nonempty (Continuation z c a u w t R.raw R.ch) := by
  obtain ⟨n, f₀, hf₀, -, -, start, hsame, hcont⟩ := H.fork
  obtain ⟨hcut, hindex, rfl⟩ := P100.raw_iff.1 hf₀
  let g := inputGeometry c w
  let e := redirectDisk z a u w
  let h := redirectGeometry z c a u w
  let f := P100.recd 2 w.1 g (rationalPoint n)
  have hf : rawCut 2 w.1 g n = some f :=
    P100.raw_iff.2 ⟨hcut, hindex, rfl⟩
  have hcomp : complementAt w.1 g f.time = complementAt e h start := by
    obtain ⟨φ, hc, hm, h0, ht, htrace⟩ := hsame
    rw [← ht]
    exact (P474.complement_prefix (d := w.1) (e := e) hc hm h0
      (fun r hr => (htrace r hr).1) le_rfl).symm
  have hdom : f.chart '' IGBlueprint.D = targetComponent e h start :=
    P972.boundaryTarget_of w.1 e g h H.marks H.redirect_marks H.fair
      H.redirect_fair.1 n f start hf hcomp
      ⟨_, hcont.1.2.1, hcont.2.1⟩
  have hoff : e.2 ∉ parentTrace e h '' Icc 0 start := by
    rintro ⟨s, -, hs⟩
    exact P112.trace_ne H.redirect_marks H.redirect_fair.1 s hs
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (P104.trace_closed H.redirect_fair.1 start).isOpen_compl e.2 hoff
  have hcap : P104.cap e.2 ε ⊆ f.chart '' IGBlueprint.D := by
    rw [hdom]
    exact P104.cap_sub H.redirect_marks.2.1
      (P112.target_spec H.redirect_marks H.redirect_fair.1 start) hε
      (fun x hx => ⟨hx.1, hball hx.2⟩)
  have hcuts := (P100.raw_iff.1 R.raw_eq).1
  have hchart : P112.Cht (bornRegion w.1 g (rationalPoint R.index)) R.ch.chart := by
    rw [R.pinched, (P100.raw_iff.1 R.raw_eq).2.2]
    exact hcuts.chart H.marks H.fair
  have hsource : R.ch.disk.2 ∈ S04.boundaryCircle := by
    rw [R.pinched]
    exact (P112.pinch_run H.marks H.fair.1 H.fair.2 R.raw_eq).2.2.1
  have hlabel : (childDisk c a u w t R.ch).2 ∈ S04.boundaryCircle :=
    P91.label_mem _ hsource _
  have hclosure : e.2 ∈ closure (bornRegion w.1 g (rationalPoint R.index)) := by
    rw [← hl]
    exact hchart.bdry hlabel
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.1 hclosure ε hε
  have hxf : x ∈ f.chart '' IGBlueprint.D :=
    hcap ⟨hcuts.sub hx, by simpa only [Metric.mem_ball, dist_comm] using hdist⟩
  have hfchart : P112.Cht (bornRegion w.1 g (rationalPoint n)) f.chart :=
    hcut.chart H.marks H.fair
  have hxf' : x ∈ bornRegion w.1 g (rationalPoint n) :=
    hfchart.bij.image_eq ▸ hxf
  have hn : R.index = n := by
    by_contra hne
    exact Set.disjoint_left.1 (P149.rawCut_regions_disjoint R.raw_eq hf hne) hx hxf'
  have heq : R.raw = f := by
    apply Option.some.inj
    rw [← R.raw_eq, hn]
    exact hf
  let f₀ := P100.recd 2 (geometricMarks w.1.1.2 w.1.2) g (rationalPoint n)
  have htime : R.raw.time = f₀.time := by rw [heq]; rfl
  have hmap : R.ch.chart = f₀.chart := by rw [R.pinched, heq]; rfl
  have hin : (childDisk c a u w t R.ch).1.2 =
      incomingPrime (geometricMarks w.1.1.2 w.1.2) g f₀ := by
    change R.ch.disk.2 = _
    rw [R.pinched, heq]
    rfl
  have htarget : (childDisk c a u w t R.ch).2 = primePreimage f₀.chart e.2 := by
    rw [← hmap]
    exact hp
  obtain ⟨rate, hrate, htrace, htours⟩ := hcont.2.2
  have hgeo : childGeometry c a u w t R.ch =
      S44.geo c (incomingPrime (geometricMarks w.1.1.2 w.1.2) g f₀)
        (primePreimage f₀.chart e.2) (pullAdd dWin f₀.chart (fun _ => 0) w.2) := by
    unfold childGeometry childField
    rw [hin, htarget, hmap]
  refine ⟨⟨start, rate, hrate, ?_, ?_, ?_⟩⟩
  · rw [htime]
    exact hsame
  · intro s
    change parentTrace e h (start + s) = _
    rw [hmap, hgeo]
    change parentTrace (geometricMarks e.1.2 e.2) h (start + s) =
      f₀.chart (parentTrace (geometricMarks (childDisk c a u w t R.ch).1.2
        (childDisk c a u w t R.ch).2) _ (rate * s))
    rw [hin, htarget]
    exact htrace s
  · intro s
    rw [hgeo]
    exact htours s

end CriticalFK.P980
