{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.BRDiskImage where

-- The retained Path-normalized BR hemisphere panel is the actual image
-- of a square disk.  The fibrant identity calculation is compared back
-- to that same panel with both original cap paths still present.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Equality.Base as E
import Cubical.Data.Equality.Conversion as EC
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere as B
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as P
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.FibrantLabelTransport as F
import SyntheticGeometry.BS3.Selected.FibrantLongitudeFrames as Frames
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Cn
import SyntheticGeometry.BS3.Selected.ConeReader as Reader

private
  Interval = B.Interval
  between : (i j : Interval) → i E.≡ j
  between i j = EC.pathToEq (B.between i j)
  fixed : (i : Interval) → between i i E.≡ E.refl
  fixed i = EC.pathToEq (cong EC.pathToEq (B.between-fixed i) ∙ EC.pathToEq-eqToPath E.refl)

  module Source = F.Labels (S.merid {A = Interval})
  source = P.native B.disk

  disk : Cn.Disk
  disk .fst i = Source.change E.refl (between i S.south) E.refl
    (between S.north (B.mirror i)) (source .fst i)
  disk .snd .fst = Source.mark-vertical (source .snd .fst)
    E.refl (between S.north S.south) (between S.north S.south) E.refl
  disk .snd .snd = Source.mark-horizontal (source .snd .snd)
    E.refl (between S.south S.south) E.refl (between S.north S.north)
    (fixed S.south) (fixed S.north)

  eq-compose : {A : Type₀} {a b c : A} (p : a E.≡ b) (q : b E.≡ c)
    → EC.eqToPath (p E.∙ q) ≡ EC.eqToPath p ∙ EC.eqToPath q
  eq-compose E.refl q = lUnit (EC.eqToPath q)

module Closed (k : Real) where
  module H = B.ClosedHalf k
  module O = P.Closed k
  module EFrame = Frames.Closed k
  module Target = F.Labels (S.merid {A = C})
  module Naturality = F.SuspensionMap (B.chamber k)
  module Output = R.Sections (λ i → P.MarkedSquare (B.chamber k i)) S.north S.south
    (R.vertical (S.merid S.north) (S.merid S.south))
    (R.horizontal (S.merid S.north) (S.merid S.south))
  ch = B.chamber k
  f = S.suspFun ch

  private
    mirror-eq : (i : Interval) → ch (B.mirror i) E.≡ S.invSusp (ch i)
    mirror-eq S.north = E.refl
    mirror-eq S.south = E.refl
    mirror-eq (S.merid tt i) = E.refl
    mirror-read : (i : Interval) → EC.eqToPath (mirror-eq i) ≡ B.mirror-natural k i
    mirror-read S.north = refl
    mirror-read S.south = refl
    mirror-read (S.merid tt i) = refl
    mirror-read-canonical : (i : Interval) → EC.eqToPath (mirror-eq i) ≡ Cn.mirror-natural k i
    mirror-read-canonical S.north = refl
    mirror-read-canonical S.south = refl
    mirror-read-canonical (S.merid tt i) = refl

    frame : EFrame.Frame
    frame .fst .fst (i , j) = ch j
    frame .fst .snd B.upper-side i = E.refl
    frame .fst .snd B.lower-side i = E.ap ch (between S.north (B.mirror i)) E.∙ mirror-eq i
    frame .fst .snd B.diagonal-side i = E.ap ch (between i S.south)
    frame .snd .fst = E.unitR (E.ap ch (between S.north S.north)) E.∙ E.ap (E.ap ch) (fixed S.north)
    frame .snd .snd .fst = E.sym (E.unitR (E.ap ch (between S.north S.south)))
    frame .snd .snd .snd = E.ap (E.ap ch) (fixed S.south)

    raw-layout = O.layout H.hemisphere-chart
    mapped : P.Layout.Panels raw-layout
    mapped .fst i = R.map-square f (source .fst i)
    mapped .snd .fst = cong (R.map-square f) (source .snd .fst)
      ∙ R.Mapping.vertical-cap f (S.merid S.north) (S.merid S.north)
    mapped .snd .snd = cong (R.map-square f) (source .snd .snd)
      ∙ R.Mapping.horizontal-cap f (S.merid S.north) (S.merid S.south)

    composed : mapped ≡ P.native (f ∘ B.disk)
    composed h .fst i = R.map-square f (source .fst i)
    composed h .snd .fst = R.Composition.vertical-compose B.disk f
      (Jn.push S.south S.north) (Jn.push S.north S.north) h
    composed h .snd .snd = R.Composition.horizontal-compose B.disk f
      (Jn.push S.south S.north) (Jn.push S.south S.south) h

    whole : (z : Jn.join Interval Interval) → f (B.disk z) ≡ P.realize raw-layout z
    whole (Jn.inl i) = refl
    whole (Jn.inr j) = refl
    whole (Jn.push i j t) = refl
    raw-image : mapped ≡ P.standard raw-layout
    raw-image = composed ∙ (λ h → P.native (λ z → whole z h))

    read-ap : {a b : Interval} (p : a ≡ b) → EC.eqToPath (E.ap ch (EC.pathToEq p)) ≡ cong ch p
    read-ap p = sym (EC.eqToPath (EC.congPath≡ap ch (EC.pathToEq p)))
      ∙ cong (cong ch) (EC.eqToPath-pathToEq p)

    edge-read : (side : B.Side) (i : Interval)
      → EFrame.forget frame .fst .snd side i ≡ H.hemisphere-edges side i
    edge-read B.upper-side i = refl
    edge-read B.lower-side i = eq-compose (E.ap ch (between S.north (B.mirror i))) (mirror-eq i)
      ∙ cong₂ _∙_ (read-ap (B.between S.north (B.mirror i))) (mirror-read i)
    edge-read B.diagonal-side i = read-ap (B.between i S.south)

    frame-read : EFrame.forget frame ≡ H.hemisphere-chart
    frame-read = Σ≡Prop H.compatible-prop
      (λ h → (λ { (i , j) → ch j }) , λ side i → edge-read side i h)

    normalize-read : EFrame.normalize frame mapped ≡ O.normalize H.hemisphere-chart mapped
    normalize-read = EFrame.normalized-path frame mapped
      ∙ (λ h → O.normalize (frame-read h) mapped)

    send-eq : Cn.Disk → Output.Data
    send-eq d .fst i = Target.change E.refl E.refl E.refl (mirror-eq i)
      (Reader.map-panel f d .fst i)
    send-eq d .snd = Reader.map-panel f d .snd

    send-path : Cn.Disk → Output.Data
    send-path d .fst i = R.Labels.change S.merid refl refl refl (EC.eqToPath (mirror-eq i))
      (Reader.map-panel f d .fst i)
    send-path d .snd .fst = R.Labels.mark-vertical S.merid (Reader.map-panel f d .snd .fst)
      refl refl refl refl
    send-path d .snd .snd = R.Labels.mark-horizontal S.merid (Reader.map-panel f d .snd .snd)
      refl refl refl refl refl refl

    send-eq-path : (d : Cn.Disk) → send-eq d ≡ send-path d
    send-eq-path d = Output.fixed-path _ _
      (λ i → Target.change-path E.refl E.refl E.refl (mirror-eq i) (Reader.map-panel f d .fst i))
      (Target.vertical-path (Reader.map-panel f d .snd .fst) E.refl E.refl E.refl E.refl)
      (Target.horizontal-path (Reader.map-panel f d .snd .snd) E.refl E.refl E.refl E.refl E.refl E.refl)

    send-original : (d : Cn.Disk) → send-path d ≡ Cn.Send.send-panel k d
    send-original d h .fst i = R.Labels.change S.merid refl refl refl (mirror-read-canonical i h)
      (Reader.map-panel f d .fst i)
    send-original d h .snd .fst = R.Labels.mark-vertical S.merid (Reader.map-panel f d .snd .fst)
      refl refl refl refl
    send-original d h .snd .snd = R.Labels.mark-horizontal S.merid (Reader.map-panel f d .snd .snd)
      refl refl refl refl refl refl

    marked-image : send-eq disk ≡ EFrame.normalize frame mapped
    marked-image = Output.fixed-path _ _
      (λ i → Naturality.push E.refl (between i S.south) E.refl (between S.north (B.mirror i))
        (mirror-eq i) (source .fst i))
      (Naturality.push-vertical (source .snd .fst) E.refl
        (between S.north S.south) (between S.north S.south) E.refl)
      (Naturality.push-horizontal (source .snd .snd) E.refl
        (between S.south S.south) E.refl (between S.north S.north) (fixed S.south) (fixed S.north))

  hemisphere-disk : Σ Cn.Disk (λ d → O.panel H.hemisphere-chart ≡ Cn.Send.send-panel k d)
  hemisphere-disk = disk , sym
      (marked-image ∙ normalize-read ∙ cong (O.normalize H.hemisphere-chart) raw-image)
    ∙ send-eq-path disk ∙ send-original disk

  marked-disk : Σ Cn.Disk (λ d → ((λ i → P.marked (ch i)) , (P.marked-north , P.marked-south))
    ≡ Cn.Send.send-panel k d)
  marked-disk = hemisphere-disk .fst , O.marked-disk-restriction ∙ hemisphere-disk .snd

module Canonical = Cn.Canonical Real
actual : Canonical.G.Relative
actual = P.marked , P.marked-north , P.marked-south

relative-canonical : actual ≡ Canonical.canonical
relative-canonical = Canonical.G.paste actual Canonical.canonical λ k → Closed.marked-disk k .snd
  ∙ cong (Cn.Send.send-panel k)
    (isContr→isProp Cn.disk-contr (Closed.marked-disk k .fst) (Cn.disk-contr .fst))
  ∙ sym (Canonical.canonical-panel k)

uniform : (s : C) → P.marked s ≡ Canonical.canonical .fst s
uniform s = cong (λ v → v .fst s) relative-canonical
