{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module DeloopingHopfClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (_≃∙_; _→∙_)
open import Cubical.Data.Sigma using (Σ; _,_; fst; snd)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Closed as B

loop-coordinate : ((B.point ≡ B.point) , refl) ≃∙ S₊∙ 3
loop-coordinate = B.loops-sphere

projective-limit : B.HP∞∙ ≃∙ B.BS3∙
projective-limit = B.projective-limit-pointed

multiply : S₊ 7 → S₊ 7 → S₊ 7
multiply = B.Octonion.octonion-product

left-unit : (x : S₊ 7) → multiply (ptSn 7) x ≡ x
left-unit = B.Octonion.octonion-left-unit

right-unit : (x : S₊ 7) → multiply x (ptSn 7) ≡ x
right-unit = B.Octonion.octonion-right-unit

family : S₊ 8 → Type
family = B.Octonion.Family

total : (Σ (S₊ 8) family , (S.north , ptSn 7)) ≃∙ S₊∙ 15
total = B.Octonion.total

projection : S₊∙ 15 →∙ S₊∙ 8
projection = B.Octonion.projection

base-fibre : (fiber (projection .fst) S.north , (ptSn 15 , projection .snd)) ≃∙ S₊∙ 7
base-fibre = B.Octonion.base-fiber

all-fibres : (x : S₊ 8) → PT.∥ fiber (projection .fst) x ≃ S₊ 7 ∥₁
all-fibres = B.Octonion.all-fibers
