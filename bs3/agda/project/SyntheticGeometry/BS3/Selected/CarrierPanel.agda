{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierPanel where

-- The complete signed longitude panel in the actual contractible
-- carrier.  Its section is the inverse reading of the retained columns;
-- the two caps are paths in that same carrier.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.CarrierColumns as Carrier
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Sweep
import SyntheticGeometry.BS3.Selected.TransverseConeChart as Cone
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as Edges
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
import SyntheticGeometry.BS3.Selected.ConeImage as Image
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval; mirror)

index : Interval → Jn.join Bool Unit
index S.north = Jn.inl true
index S.south = Jn.inl false
index (S.merid tt i) = (Jn.push true tt ∙ sym (Jn.push false tt)) i

module Motion (input : Signed.Info not) where
  module Draw = Carrier.Draw Bool not (input .fst)
    using (K; Carrier; core; mirror; local-edge; shape; drawing; carrier-contractible)
  module Source = Cone.Chart Bool Bool Unit using (write)
  n s : Draw.Carrier
  n = Draw.core (Jn.inl true)
  s = Draw.core (Jn.inl false)
  leg : Interval → n ≡ s
  leg i = O.pair (Draw.local-edge true (index i)) (Draw.local-edge false (index i))
  incoming : Interval → s ≡ n
  incoming i = O.pair (Draw.local-edge false (Draw.mirror (index i)))
    (Draw.local-edge true (Draw.mirror (index i)))
  left : (i : Bool) → Draw.core (Jn.inl (not i)) ≡ Draw.core (Jn.inl i)
  left i = cong Draw.core (input .fst (Jn.inl i))

  raw : (i : Interval) → R.Oriented (sym (left true)) (left false) (leg i) (sym (incoming i))
  raw i j k = O.read (Draw.drawing (index i)) true false k (~ j)

  paths-contractible : isContr (n ≡ s)
  paths-contractible = isContr→isContrPath Draw.carrier-contractible n s
  north-mark : sym (left true) ≡ leg S.north
  north-mark = isContr→isProp paths-contractible _ _
  south-mark : left false ≡ leg S.south
  south-mark = isContr→isProp paths-contractible _ _
  reflected-mark : (i : Interval) → sym (incoming i) ≡ leg (mirror i)
  reflected-mark i = isContr→isProp paths-contractible _ _
  section : (i : Interval) → R.Oriented (leg S.north) (leg S.south) (leg i) (leg (mirror i))
  section i = Edges.change north-mark south-mark refl (reflected-mark i) (raw i)

  squares-contractible : (i : Interval)
    → isContr (R.Oriented (leg S.north) (leg S.south) (leg i) (leg (mirror i)))
  squares-contractible i = isOfHLevelPathP 0
    (isContr→isContrPath Draw.carrier-contractible _ _) _ _
  panel : Reader.Panels (n , s , leg)
  panel = section ,
    isContr→isProp (squares-contractible S.north) (section S.north) (R.vertical (leg S.north) (leg S.south)) ,
    isContr→isProp (squares-contractible S.south) (section S.south) (R.horizontal (leg S.north) (leg S.south))

  module Read = Reader.Reader Draw.carrier-contractible leg

  module Chart (A B : Type₀) (e : A ≃ B) (k : B) where
    module Longitude = U.Longitude A B e using (read; read2; edge)
    module Inclusion = Cone.Include {A = Bool} {B = Bool} {C = B} {D = Unit} (λ _ → k)
      using (chart; nested; comparison)
    inner : Draw.K → Jn.join Bool B
    inner = Jn.join→ (λ b → b) (λ _ → k)
    value : Interval → Jn.join Bool B
    value i = inner (index i)
    value-read : (i : Interval) → Longitude.read (value i) ≡ Canonical.chamber (invEq e k) i
    value-read S.north = refl
    value-read S.south = refl
    value-read (S.merid tt i) j =
      (congFunct (Longitude.read ∘ inner) (Jn.push true tt) (sym (Jn.push false tt))
        ∙ sym (rUnit (S.merid (invEq e k)))) j i

    map : Draw.Carrier → S.Susp (S.Susp A)
    map = Longitude.read2 ∘ Inclusion.chart

    raw-leg : (i : Interval) → cong Source.write (U.arc (index i)) ≡ leg i
    raw-leg i = congFunct Source.write (Jn.push true (index i)) (sym (Jn.push false (index i)))
    forward-leg : (i : Interval)
      → cong map (cong Source.write (U.arc (index i)))
        ≡ cong Longitude.read2 (cong Inclusion.nested (U.arc (index i)))
    forward-leg i t j = Longitude.read2 (Inclusion.comparison (U.arc (index i) j) t)
    nested-leg : (i : Interval) → cong Inclusion.nested (U.arc (index i)) ≡ U.arc (value i)
    nested-leg i = congFunct Inclusion.nested (Jn.push true (index i)) (sym (Jn.push false (index i)))
    reads : (i : Interval) → cong map (leg i) ≡ S.merid (Canonical.chamber (invEq e k) i)
    reads i = cong (cong map) (sym (raw-leg i))
      ∙ forward-leg i
      ∙ cong (cong Longitude.read2) (nested-leg i)
      ∙ Longitude.edge (value i)
      ∙ cong S.merid (value-read i)

    reading : Read.Charts (S.north , S.south , λ i → S.merid (Canonical.chamber (invEq e k) i))
    reading = map , λ t → S.north , S.south , (λ i → reads i t)

    image : Reader.Panels (S.north , S.south , λ i → S.merid (Canonical.chamber (invEq e k) i))
    image = Read.action reading panel

    -- Equality of the whole normalized section and both endpoint caps.
    canonical-image : Canonical.Send.normalize (invEq e k) image
      ≡ Canonical.Send.send-panel (invEq e k) (Canonical.disk-contr .fst)
    canonical-image = Image.Image.disk-image Draw.carrier-contractible leg (invEq e k) reading panel

module Actual = Motion Signed.literal-input
