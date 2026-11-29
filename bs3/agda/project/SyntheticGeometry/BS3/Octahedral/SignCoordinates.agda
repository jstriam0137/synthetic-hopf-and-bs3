{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.SignCoordinates where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.PolygonTurns using (axis-chart; signed-chart)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (constant-fiber-equiv)
open import SyntheticGeometry.BS3.Cellular.FiberCoordinates

sign-evaluation : (U : Base) (t : T.carrier U) (i : Axes U) → Signs U i → Bool
sign-evaluation U t i v = snd (fst (fst v) t)

abstract
  sign-evaluation-is-equiv : (U : Base) (t : T.carrier U) (i : Axes U)
    → isEquiv (sign-evaluation U t i)
  sign-evaluation-is-equiv U t i = snd (compEquiv
    (coordinate-fiber (forget-sign U) fst (signed-chart U t) (axis-chart U t) (λ _ → refl) i)
    (constant-fiber-equiv Bool (fst i t)))

sign-chart : (U : Base) (t : T.carrier U) (i : Axes U) → Signs U i ≃ Bool
sign-chart U t i = sign-evaluation U t i , sign-evaluation-is-equiv U t i

coordinate-axis : (U : Base) (t : T.carrier U) {i : Axes U} (v : Signs U i)
  → fst (fst (fst v) t) ≡ fst i t
coordinate-axis U t v = cong (λ i → fst i t) (snd v)
