{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveBinomialSquareGroups where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_; _⊕_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.UniversalProjectiveRead as Read
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Algebra.SteenrodMilnorProjectivePowers as P
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open Gr.SquareMap
open Gr.SquareGroups

private
  add : (e x y : Bool) → (x ⊕ y) and e ≡ (x and e) ⊕ (y and e)
  add false false false = refl
  add false false true = refl
  add false true false = refl
  add false true true = refl
  add true false false = refl
  add true false true = refl
  add true true false = refl
  add true true true = refl
binary : Gr.SquareGroups
binary .groups _ = AC.Scalars
binary .squares n i .fst b = b and choose₂ n i
binary .squares n i .snd = makeIsGroupHom (add (choose₂ n i))

realize : Gr.SquareMap binary Read.projective
realize .component n .fst = RP.bit n
realize .component n .snd = makeIsGroupHom λ x y → sym (RP.add n x y)
realize .commutes n i false = sym (IsGroupHom.pres1 (RP.C.SqH⁺-hom n i .snd))
realize .commutes n i true = sym (P.square-on-power n i)
