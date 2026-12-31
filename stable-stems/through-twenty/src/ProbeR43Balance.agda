{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Balance where

-- The low equation determines the contribution of the primary
-- representative entirely from the first boundary coefficient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H)
open IsGroupHom

open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ)
open import FibreBinaryBoundary using (scale)
open import ProbeR43Fibre using (τ; module A)
open A using (W; π)
open import TowerProbe using (G)
open import ProbeR43Primary using (source; axis)
open import ProbeR43Signal using (signal; test)
open import ProbeWideMark using (character)
open import PointwiseAdem using (E; add)
open import R43SecondarySquare using (row)
open import ProbeR43Square using (Bridge; module With)
import ProbeR43Section as S
import R43Fold as F

private
  module B = AbGroupStr (snd Scalars)
  after : AbGroupHom (H W 55) Scalars
  after = compGroupHom (SqRed⁺Hom 55 4) character
  abstract
    cancel : (i j : Bool) → i B.+ j ≡ false → i ≡ j
    cancel false false _ = refl
    cancel true true _ = refl
    cancel false true h = sym h
    cancel true false h = h

weight : Bool
weight = fst test τ

obstruction : Bridge → typ W → E 60
obstruction h w = add 60 (F.scale 60 (axis w) weight) (With.defect h (fst π w))

module For (x : fst (H G 53)) (y : fst (H G 54)) where
  primary : typ W → E 60
  primary w = row (fst (fst (S.first x)) (fst source w)) (fst (fst (S.second y)) (fst source w))
  term : Bridge → Bool → typ W → E 60
  term h i w = add 60 (primary w) (F.scale 60 (With.defect h (fst π w)) i)
  Low : Bool → Type
  Low i = SqRed⁺ 53 2 (coHomFun∙ 53 source x +ₕ∙ scale W 53 τ i) ≡ 0ₕ∙ 55

  abstract
    forced : (i : Bool) → Low i → fst signal x ≡ fst test (scale W 53 τ i)
    forced i e = cancel (fst signal x) (fst test (scale W 53 τ i))
      (sym (pres· (snd test) (coHomFun∙ 53 source x) (scale W 53 τ i))
        ∙ cong (fst after) e ∙ pres1 (snd after))
    compare : (h : Bridge) (i : Bool) → Low i → (w : typ W) →
      term h i w ≡ F.scale 60 (obstruction h w) i
    compare h false e w = cong (λ z → add 60 z (0ₖ 60)) (S.formula x y w
      ∙ cong (F.scale 60 (axis w)) (forced false e ∙ pres1 (snd test)))
        ∙ rUnitₖ 60 (0ₖ 60)
    compare h true e w = cong (λ z → add 60 z (With.defect h (fst π w)))
      (S.formula x y w ∙ cong (F.scale 60 (axis w)) (forced true e))
