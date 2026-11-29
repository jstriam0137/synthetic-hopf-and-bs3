{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.NormalGeneration where

-- The actual finite 48-element normal form proves normal generation.
-- Passing through its checked 24-element quotient gives the rotation
-- statement used by the frame-family connectivity argument.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (toℕ)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as BO
import SyntheticGeometry.BS3.Octahedral.Rotations as R

conjugate : BO.Form → BO.Form → BO.Form
conjugate g h = BO.multiply (BO.multiply g h) (BO.inverse g)

qx qy : BO.Form
qx = conjugate BO.c BO.a
qy = conjugate (BO.power BO.c 2) BO.a

u-word : BO.u ≡ BO.multiply BO.a (BO.power qy 2)
u-word = refl

c-word : BO.c ≡ BO.multiply (BO.power BO.a 5) qx
c-word = refl

module Binary {ℓ : Level} {K : Group ℓ}
  (f : GroupHom BO.binary-octahedral-group K)
  (zero-a : f .fst BO.a ≡ GroupStr.1g (K .snd)) where
  private
    module K = GroupStr (K .snd)
    module F = IsGroupHom (f .snd)

    multiply-zero : (g h : BO.Form) → f .fst g ≡ K.1g → f .fst h ≡ K.1g
      → f .fst (BO.multiply g h) ≡ K.1g
    multiply-zero g h e d = F.pres· g h ∙ cong₂ K._·_ e d ∙ K.·IdL K.1g

    power-zero : (g : BO.Form) (n : ℕ) → f .fst g ≡ K.1g → f .fst (BO.power g n) ≡ K.1g
    power-zero g zero e = F.pres1
    power-zero g (suc n) e = multiply-zero g (BO.power g n) e (power-zero g n e)

    conjugate-zero : (g : BO.Form) → f .fst (conjugate g BO.a) ≡ K.1g
    conjugate-zero g = F.pres· (BO.multiply g BO.a) (BO.inverse g)
      ∙ cong₂ K._·_ (F.pres· g BO.a ∙ cong (f .fst g K.·_) zero-a ∙ K.·IdR (f .fst g))
        (F.presinv g)
      ∙ K.·InvR (f .fst g)

    zero-u : f .fst BO.u ≡ K.1g
    zero-u = cong (f .fst) u-word
      ∙ multiply-zero BO.a (BO.power qy 2) zero-a
        (power-zero qy 2 (conjugate-zero (BO.power BO.c 2)))

    zero-c : f .fst BO.c ≡ K.1g
    zero-c = cong (f .fst) c-word
      ∙ multiply-zero (BO.power BO.a 5) qx (power-zero BO.a 5 zero-a) (conjugate-zero BO.c)

  quarter-turn-normally-generates : (x : BO.Form) → f .fst x ≡ K.1g
  quarter-turn-normally-generates x = cong (f .fst) (BO.normal-form x)
    ∙ multiply-zero
      (BO.multiply (BO.power BO.a (toℕ (x .snd .snd))) (BO.power BO.u (toℕ (x .snd .fst))))
      (BO.power BO.c (toℕ (x .fst)))
      (multiply-zero (BO.power BO.a (toℕ (x .snd .snd))) (BO.power BO.u (toℕ (x .snd .fst)))
        (power-zero BO.a _ zero-a) (power-zero BO.u _ zero-u))
      (power-zero BO.c _ zero-c)

quarter : R.Rotation
quarter = R.quotient BO.a

quarter-normally-generates : {ℓ : Level} {K : Group ℓ}
  → (f : GroupHom R.rotation-group K) → f .fst quarter ≡ GroupStr.1g (K .snd)
  → (r : R.Rotation) → f .fst r ≡ GroupStr.1g (K .snd)
quarter-normally-generates f zero-a r = cong (f .fst) (sym (R.quotient-section r))
  ∙ Binary.quarter-turn-normally-generates (compGroupHom R.quotient-hom f) zero-a (R.lift-rotation r)
