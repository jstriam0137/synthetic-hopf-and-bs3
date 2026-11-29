{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.SpinCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
import Cubical.ZCohomology.Properties as Integral
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K

Loop3 : Type₀
Loop3 = typ (Ω (coHomK-ptd 3))

encode : K.K → Loop3
encode = Integral.Kn→ΩKn+1 2

abstract
  injective : (x y : K.K) → encode x ≡ encode y → x ≡ y
  injective = isoFunInjective (Integral.Iso-Kn-ΩKn+1 2)
  hom : (x y : K.K) → encode (x +ₖ y) ≡ encode x ∙ encode y
  hom = Integral.Kn→ΩKn+1-hom 2
  at-zero : encode K.point ≡ refl
  at-zero = Integral.Kn→ΩKn+10ₖ 2
