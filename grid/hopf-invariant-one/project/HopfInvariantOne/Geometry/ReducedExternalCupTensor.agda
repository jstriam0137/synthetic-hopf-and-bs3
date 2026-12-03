{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ReducedExternalCupTensor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Algebra.TensorDirectSum as Tensor
import HopfInvariantOne.Geometry.ExternalSquareProduct as Exterior
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Linearity

module At (X Y : Pointed₀) (p q : ℕ) where
  L = coHomRedGr p ℤ/2 X
  R = coHomRedGr q ℤ/2 Y
  H = coHomRedGr (p + q) ℤ/2 (X ⋀∙ Y)
  private module B = Linearity.At X Y p q using (cross; left; right; right-hom)
  cup : AbGroupHom (L ⨂ R) H
  cup = ⨂→AbGroup-elim-hom {A = L} {B = R} H (λ z → B.cross (z .fst) (z .snd)) B.right
    (λ a b v → B.left v a b) (IsGroupHom.pres1 (B.right-hom (0ₕ∙ p) .snd))
  pure : (x : L .fst) (y : R .fst) → cup .fst (_⊗_ {AGr = L} {BGr = R} x y) ≡ B.cross x y
  pure x y = refl

module Pullback {X Y X′ Y′ : Pointed₀} (f : X′ →∙ X) (g : Y′ →∙ Y) (p q : ℕ) where
  private
    module S = At X Y p q
    module T = At X′ Y′ p q
    pull : AbGroupHom S.H T.H
    pull = coHomHom∙ (p + q) (f ⋀→∙ g)
    inputs : AbGroupHom (S.L ⨂ S.R) (T.L ⨂ T.R)
    inputs = inducedHom⨂ (coHomHom∙ p f) (coHomHom∙ q g)
  natural : (z : (S.L ⨂ S.R) .fst) → pull .fst (S.cup .fst z) ≡ T.cup .fst (inputs .fst z)
  natural = Tensor.Tensor.hom-agreement S.L S.R T.H (compGroupHom S.cup pull) (compGroupHom inputs T.cup)
    (Exterior.Pullback.natural f g p q)
