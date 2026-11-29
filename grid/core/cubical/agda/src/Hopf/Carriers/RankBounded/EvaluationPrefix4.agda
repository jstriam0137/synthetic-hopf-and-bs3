{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.RankBounded.EvaluationPrefix4 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation9 as Reading
import Hopf.Carriers.RankBounded.Projection4 as Projection

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (tf tl : D → D → Type ℓ)
  (tw : {p q : D} → tf p q → tl p q) (dim : D → ℕ)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  (X : Type ℓ) where

  module R = Reading.Construction C D pr le weak rank ident tf tl tw dim T propT inside X
  module P = Projection.Construction C pr le weak rank ident
  module S = P.S
  module Target = R.Target

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Reader = R.Solid solid

    model5 : Reader.Model5 → Reader.Model4
    model5 m = Reader.previous5 m

    model6 : Reader.Model6 → Reader.Model4
    model6 m = model5 (Reader.previous6 m)

    model7 : Reader.Model7 → Reader.Model4
    model7 m = model6 (Reader.previous7 m)

    model8 : Reader.Model8 → Reader.Model4
    model8 m = model7 (Reader.previous8 m)

    model9 : Reader.Model9 → Reader.Model4
    model9 m = model8 (Reader.previous9 m)

    module At (U : S.Region) (V : R.E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : R.Image U V) where
      module Drop = P.At U X
      unit = Target.const9 V {X = X}

      abstract
        prefix5 : (m : Reader.Model5) →
          postcomposeNormalized unit (S.const5 U {X = X}) Drop.drop5
            (Reader.readPair5 m U V propV image)
          ≡ Reader.readPair4 (model5 m) U V propV image
        prefix5 m = Reader.prefixPair5 m U V propV image

      abstract
        prefix6 : (m : Reader.Model6) →
          postcomposeNormalized unit (S.const6 U {X = X}) Drop.drop6
            (Reader.readPair6 m U V propV image)
          ≡ Reader.readPair4 (model6 m) U V propV image
        prefix6 m = cong (postcomposeNormalized unit (S.const5 U {X = X}) Drop.drop5)
          (Reader.prefixPair6 m U V propV image) ∙ prefix5 (Reader.previous6 m)

      abstract
        prefix7 : (m : Reader.Model7) →
          postcomposeNormalized unit (S.const7 U {X = X}) Drop.drop7
            (Reader.readPair7 m U V propV image)
          ≡ Reader.readPair4 (model7 m) U V propV image
        prefix7 m = cong (postcomposeNormalized unit (S.const6 U {X = X}) Drop.drop6)
          (Reader.prefixPair7 m U V propV image) ∙ prefix6 (Reader.previous7 m)

      abstract
        prefix8 : (m : Reader.Model8) →
          postcomposeNormalized unit (S.const8 U {X = X}) Drop.drop8
            (Reader.readPair8 m U V propV image)
          ≡ Reader.readPair4 (model8 m) U V propV image
        prefix8 m = cong (postcomposeNormalized unit (S.const7 U {X = X}) Drop.drop7)
          (Reader.prefixPair8 m U V propV image) ∙ prefix7 (Reader.previous8 m)

      abstract
        prefix9 : (m : Reader.Model9) →
          postcomposeNormalized unit (S.const9 U {X = X}) Drop.drop9
            (Reader.readPair9 m U V propV image)
          ≡ Reader.readPair4 (model9 m) U V propV image
        prefix9 m = cong (postcomposeNormalized unit (S.const8 U {X = X}) Drop.drop8)
          (Reader.prefixPair9 m U V propV image) ∙ prefix8 (Reader.previous9 m)

