{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthThirdBound where

-- Bound the kernel before choosing any chart on a sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ThreeByThree using (Period)
import TwelfthFourthTest as F
open IsGroupHom
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import StemThree.FiniteFamilyBound using (Bound; image-via; ImageBound)
open import FiveFibre using (James; Agreement)
import FiveJames
import TwelfthBoundaryCube as Boundary
import TwelfthQuaternionicTest as R
import TwelfthThreePeriod as Three

-- On the part killed by four the comparison fibre is invisible.
-- The entire suspension kernel on this part fits in the boundary cube.
Member : fst F.A → Type₀
Member x = Period 4 F.A x × isInKer F.E x

Kernel = Σ (fst F.A) Member

abstract
  same : {x y : Kernel} → fst x ≡ fst y → x ≡ y
  same = Σ≡Prop (λ _ → isProp× (S.squash₂ _ _) (S.squash₂ _ _))

private
  module At (h : James) (p : Agreement h) where
    module J = R.Test.On h p
    module B = Boundary.At h p
    module L = Three.Halves J.include J.divide
    module U = Torsion F.A (π'-comm 14 {A = S₊∙ 4}) 4
    V = π'Gr 15 J.V.F.fib
    restricted : GroupHom U.group V
    fst restricted x = fst J.include (fst x)
    snd restricted = makeIsGroupHom λ x y → pres· (snd J.include) (fst x) (fst y)
    read : Kernel → fst V
    read x = fst J.include (fst x)

    abstract
      injective : isInjective restricted
      injective (x , t) q = Σ≡Prop (λ _ → S.squash₂ _ _) (L.trivial 2 x t q)

      unique : (x y : Kernel) → read x ≡ read y → x ≡ y
      unique x y q = same (cong fst (isInjective→isMono restricted injective
        {fst x , fst (snd x)} {fst y , fst (snd y)} q))

      bound : Bound 8 Kernel
      bound m f = T.map (λ { (c , q) → c , λ i j r → unique (f i) (f j) (q i j r) })
        (image-via read (fst B.d) (λ { (x , _ , t) → J.boundary x t }) B.bound m f)

abstract
  bound : Bound 8 Kernel
  bound m f = T.rec T.squash₁ (λ { (h , p) → At.bound h p m f }) FiveJames.extension
