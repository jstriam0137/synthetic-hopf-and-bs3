{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierPairReflection where

-- The reflected pair gauge follows the very same full carrier read as
-- the outgoing gauge.  The intermediate mirror-index path is retained.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierEdgeProjection as Projection
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.ColumnNormalization as Normalization

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module F = Fixed.Motion input B k
  module E = Projection.Motion input B k
  module N = Normalization.Construction input B
  mirror : F.D.K → F.D.K
  mirror = J.join→ not (λ x → x)

  module At (q : F.D.K) where
    v = mirror q
    p = O.Shape.outgoing (F.D.shape v) true
    r = O.Shape.outgoing (F.D.shape v) false
    source = Pair.turn p r
    mapped = cong (cong F.E.chart) source
    middle = Pair.turn (J.push true (F.P.index k v)) (J.push false (F.P.index k v))
    last = cong U.arc (F.H.mirror-index q)
    end = N.reflected (F.P.index k q)

    private
      coordinate : E.At.inc-coordinate q ∙ middle
        ≡ Pair.turn (cong F.E.chart p) (cong F.E.chart r) ∙ E.At.out-coordinate v
      coordinate = Square→compPath (λ t u → Pair.turn
        (F.Shape.outgoing (F.coordinates v t) true)
        (F.Shape.outgoing (F.coordinates v t) false) u)

      mirror-coordinate : E.At.inc-last q ∙ end ≡ middle ∙ last
      mirror-coordinate = Square→compPath (λ t u → Pair.turn
        (J.push true (F.H.mirror-index q t))
        (J.push false (F.H.mirror-index q t)) u)

      before-last : mapped ∙ (E.At.out-map v ∙ E.At.out-coordinate v)
        ≡ E.At.inc-map q ∙ E.At.inc-coordinate q ∙ middle
      before-last = assoc mapped (E.At.out-map v) (E.At.out-coordinate v)
        ∙ cong (_∙ E.At.out-coordinate v) (Pair.natural F.E.chart p r)
        ∙ sym (assoc (E.At.inc-map q)
          (Pair.turn (cong F.E.chart p) (cong F.E.chart r)) (E.At.out-coordinate v))
        ∙ cong (E.At.inc-map q ∙_) (sym coordinate)

      after-last : (E.At.inc-map q ∙ E.At.inc-coordinate q ∙ middle) ∙ last
        ≡ (E.At.inc-map q ∙ E.At.inc-coordinate q ∙ E.At.inc-last q) ∙ end
      after-last = sym (assoc (E.At.inc-map q) (E.At.inc-coordinate q ∙ middle) last)
        ∙ cong (E.At.inc-map q ∙_) (sym (assoc (E.At.inc-coordinate q) middle last))
        ∙ cong (λ u → E.At.inc-map q ∙ E.At.inc-coordinate q ∙ u) (sym mirror-coordinate)
        ∙ cong (E.At.inc-map q ∙_) (assoc (E.At.inc-coordinate q) (E.At.inc-last q) end)
        ∙ assoc (E.At.inc-map q) (E.At.inc-coordinate q ∙ E.At.inc-last q) end

    image : mapped ∙ F.At.outgoing v ∙ last
      ≡ F.At.incoming q ∙ end
    image = cong (λ u → mapped ∙ u ∙ last) (E.At.outgoing v)
      ∙ assoc mapped (E.At.out-map v ∙ E.At.out-coordinate v) last
      ∙ cong (_∙ last) before-last
      ∙ after-last
      ∙ cong (_∙ end) (sym (E.At.incoming q))
