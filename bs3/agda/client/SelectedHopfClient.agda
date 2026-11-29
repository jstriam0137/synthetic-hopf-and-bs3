{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SelectedHopfClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (_≃∙_; _→∙_)
open import Cubical.Data.Sigma using (Σ; _,_; fst; snd)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.Closed as C
import SyntheticGeometry.BS3.Selected.HopfStage as Stage

selected-associator : (x y z : S₊ 3)
  → Stage.sphere3-multiply (Stage.sphere3-multiply x y) z
    ≡ Stage.sphere3-multiply x (Stage.sphere3-multiply y z)
selected-associator = C.associate

multiply : S₊ 7 → S₊ 7 → S₊ 7
multiply = C.octonion-product

left-unit : (x : S₊ 7) → multiply (ptSn 7) x ≡ x
left-unit = C.octonion-left-unit

right-unit : (x : S₊ 7) → multiply x (ptSn 7) ≡ x
right-unit = C.octonion-right-unit

family : S₊ 8 → Type
family = C.Family

total : (Σ (S₊ 8) family , (S.north , ptSn 7)) ≃∙ S₊∙ 15
total = C.total

projection : S₊∙ 15 →∙ S₊∙ 8
projection = C.projection

base-fibre : (fiber (projection .fst) S.north , (ptSn 15 , projection .snd)) ≃∙ S₊∙ 7
base-fibre = C.base-fiber

all-fibres : (x : S₊ 8) → PT.∥ fiber (projection .fst) x ≃ S₊ 7 ∥₁
all-fibres = C.all-fibers
