{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierReflectedGeometry where

-- Reflection of the actual source interval, including the exact pair
-- gauges of the retained carrier read.  Source path uniqueness is used
-- only in the contractible source carrier and its contractible index.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Unit using (tt; isContrUnit)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierPairReflection as Pair
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval; mirror)

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module Source = Panel.Motion input
  module F = Fixed.Motion input B k
  module P = Pair.Motion input B k

  leg : F.D.K → Source.n ≡ Source.s
  leg q = O.pair (O.Shape.outgoing (F.D.shape q) true)
    (O.Shape.outgoing (F.D.shape q) false)

  delta : (i : Interval) → P.mirror (Panel.index i) ≡ Panel.index (mirror i)
  delta S.north = refl
  delta S.south = refl
  delta (S.merid tt t) = isProp→PathP
    (λ t → isContr→isProp (isContr→isContrPath (J.isContrJoinR isContrUnit)
      (P.mirror (Panel.index (S.merid tt t)))
      (Panel.index (mirror (S.merid tt t)))))
    refl refl t

  module At (i : Interval) where
    q = Panel.index i
    v = P.mirror q
    w = Panel.index (mirror i)
    change-index = cong (F.P.index k) (delta i)
    eta = sym (F.H.mirror-index q) ∙ change-index
    mapped = cong (cong F.E.chart) (Source.reflected-mark i)
    end = F.At.incoming q ∙ P.At.end q

    source : Source.reflected-mark i ≡ P.At.source q ∙ cong leg (delta i)
    source = isContr→isProp (isContr→isContrPath Source.paths-contractible _ _) _ _

    private
      mapped-delta = cong (cong F.E.chart) (cong leg (delta i))
      arc-delta = cong U.arc change-index
      index-naturality : mapped-delta ∙ F.At.outgoing w
        ≡ F.At.outgoing v ∙ arc-delta
      index-naturality = Square→compPath (λ t u → F.At.outgoing (delta i t) u)

      undo-last : P.At.mapped q ∙ F.At.outgoing v ≡ end ∙ sym (P.At.last q)
      undo-last = sym (compPathr-cancel (sym (P.At.last q))
          (P.At.mapped q ∙ F.At.outgoing v))
        ∙ cong (_∙ sym (P.At.last q))
          (sym (assoc (P.At.mapped q) (F.At.outgoing v) (P.At.last q)))
        ∙ cong (_∙ sym (P.At.last q)) (P.At.image q)

    image : mapped ∙ F.At.outgoing w ≡ end ∙ cong U.arc eta
    image = cong (λ p → cong (cong F.E.chart) p ∙ F.At.outgoing w) source
      ∙ cong (_∙ F.At.outgoing w)
        (congFunct (cong F.E.chart) (P.At.source q) (cong leg (delta i)))
      ∙ sym (assoc (P.At.mapped q) mapped-delta (F.At.outgoing w))
      ∙ cong (P.At.mapped q ∙_) index-naturality
      ∙ assoc (P.At.mapped q) (F.At.outgoing v) arc-delta
      ∙ cong (_∙ arc-delta) undo-last
      ∙ sym (assoc end (sym (P.At.last q)) arc-delta)
      ∙ cong (end ∙_) (sym (congFunct U.arc (sym (F.H.mirror-index q)) change-index))

    -- Expose the two chosen higher inputs without changing `image`.
    -- This lets the pole proof vary complete source and pair faces by
    -- congruence while retaining every existing transport witness.
    SourceComparison = Source.reflected-mark i ≡ P.At.source q ∙ cong leg (delta i)
    PairComparison = P.At.mapped q ∙ F.At.outgoing v ∙ P.At.last q ≡ end

    undo-last-with : PairComparison
      → P.At.mapped q ∙ F.At.outgoing v ≡ end ∙ sym (P.At.last q)
    undo-last-with pair = sym (compPathr-cancel (sym (P.At.last q))
        (P.At.mapped q ∙ F.At.outgoing v))
      ∙ cong (_∙ sym (P.At.last q))
        (sym (assoc (P.At.mapped q) (F.At.outgoing v) (P.At.last q)))
      ∙ cong (_∙ sym (P.At.last q)) pair

    image-with : SourceComparison → PairComparison
      → mapped ∙ F.At.outgoing w ≡ end ∙ cong U.arc eta
    image-with source′ pair =
      cong (λ p → cong (cong F.E.chart) p ∙ F.At.outgoing w) source′
      ∙ cong (_∙ F.At.outgoing w)
        (congFunct (cong F.E.chart) (P.At.source q) (cong leg (delta i)))
      ∙ sym (assoc (P.At.mapped q) mapped-delta (F.At.outgoing w))
      ∙ cong (P.At.mapped q ∙_) index-naturality
      ∙ assoc (P.At.mapped q) (F.At.outgoing v) arc-delta
      ∙ cong (_∙ arc-delta) (undo-last-with pair)
      ∙ sym (assoc end (sym (P.At.last q)) arc-delta)
      ∙ cong (end ∙_) (sym (congFunct U.arc (sym (F.H.mirror-index q)) change-index))

    image-exact : image-with source (P.At.image q) ≡ image
    image-exact = refl
