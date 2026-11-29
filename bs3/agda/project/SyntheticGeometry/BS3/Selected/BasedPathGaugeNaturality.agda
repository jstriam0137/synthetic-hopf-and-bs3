{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.BasedPathGaugeNaturality where

-- Naturality of the literal cap extraction. Ordinary based induction
-- varies the entire point-and-cap datum; the all-point cube is checked
-- explicitly, including constant transports from dependent Sigma.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import SyntheticGeometry.BS3.Selected.PointSaturation
import SyntheticGeometry.BS3.Selected.BasedPathGauge as Gauge

module Mapping {ℓA ℓB : Level} {A : Type ℓA} {B : Type ℓB}
  (f : A → B) (base : A) where
  module S = Gauge.Construction base
  module T = Gauge.Construction (f base)

  map : S.Based → T.Based
  map d = f (fst d) , cong f (snd d)

  Statement : (d : S.Based) → d ≡ S.centre → Type ℓB
  Statement d p = cong (cong f) (S.gauge p) ≡ T.gauge (cong map p)

  private
    left right : I → I → I → B
    left r i j = saturatePointValue base (f base) (f base) r
      (cong (cong f) (S.gauge (refl {x = S.centre})) i j)
    right r i j = saturatePointValue base (f base) (f base) r
      (T.gauge (cong map (refl {x = S.centre})) i j)

    unit : Statement S.centre refl
    unit h i j = hcomp (λ r → λ
      { (h = i0) → left r i j
      ; (h = i1) → right r i j
      ; (i = i0) → left r i0 j
      ; (i = i1) → left r i1 j
      ; (j = i0) → f base
      ; (j = i1) → f base
      }) (f base)

  natural : {d : S.Based} (p : d ≡ S.centre) → Statement d p
  natural p = J (λ d q → Statement d (sym q)) unit (sym p)
