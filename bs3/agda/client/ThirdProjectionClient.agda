{-# OPTIONS --safe --cubical --guardedness #-}
module ThirdProjectionClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.Closed as Selected
import MarkedFinalDouble as Final
import SelectedThirdDouble as Third

private
  module Result = Final.Marked Third.three-doublings

s7 : S₊ 7 → S₊ 7 → S₊ 7
s7 = Result.multiply

left-unit : (x : S₊ 7) → s7 (ptSn 7) x ≡ x
left-unit = Result.unit-left

right-unit : (x : S₊ 7) → s7 x (ptSn 7) ≡ x
right-unit = Result.unit-right

total : (Σ (S₊ 8) Result.family , (S.north , Result.at-north)) ≃∙ S₊∙ 15
total = Result.total

projection : S₊∙ 15 →∙ S₊∙ 8
projection = Result.projection

selected-projection-path : Selected.projection ≡ projection
selected-projection-path = Third.projection-agrees

fiber-at-north : (fiber (projection .fst) S.north , (ptSn 15 , projection .snd)) ≃∙ S₊∙ 7
fiber-at-north = Result.base-fiber

every-fiber : (z : S₊ 8) → PT.∥ fiber (projection .fst) z ≃ S₊ 7 ∥₁
every-fiber = Result.fibers
