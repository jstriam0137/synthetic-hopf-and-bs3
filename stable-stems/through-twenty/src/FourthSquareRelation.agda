{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourthSquareRelation where

-- The secondary ν² relation in degree 60, in a form compatible
-- with pullback and the actual cofiber connecting homomorphism.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel
open import AdamsTerms using (module At)
open IsGroupHom

row : {X : Pointed₀} → coHomRed 62 ℤ/2 X → coHomRed 64 ℤ/2 X →
  coHomRed 65 ℤ/2 X → coHomRed 68 ℤ/2 X
row a b c = SqRed⁺ 62 6 a +ₕ∙ (SqRed⁺ 64 4 b +ₕ∙ SqRed⁺ 65 3 c)

abstract
  natural : {X Y : Pointed₀} (f : X →∙ Y) (a : coHomRed 62 ℤ/2 Y) (b : coHomRed 64 ℤ/2 Y)
    (c : coHomRed 65 ℤ/2 Y) → coHomFun∙ 68 f (row a b c) ≡
      row (coHomFun∙ 62 f a) (coHomFun∙ 64 f b) (coHomFun∙ 65 f c)
  natural f a b c = pres· (snd (coHomHom∙ 68 f)) _ _
    ∙ cong₂ _+ₕ∙_ (SqRed⁺-natural 62 6 f a) (pres· (snd (coHomHom∙ 68 f)) _ _
      ∙ cong₂ _+ₕ∙_ (SqRed⁺-natural 64 4 f b) (SqRed⁺-natural 65 3 f c))

  single : {X : Pointed₀} (b : coHomRed 64 ℤ/2 X) →
    row (0ₕ∙ 62) b (0ₕ∙ 65) ≡ SqRed⁺ 64 4 b
  single {X} b = cong₂ _+ₕ∙_ (pres1 (snd (SqRed⁺Hom 62 6)))
    (cong (SqRed⁺ 64 4 b +ₕ∙_) (pres1 (snd (SqRed⁺Hom 65 3))) ∙ G.+IdR _) ∙ G.+IdL _
    where module G = AbGroupStr (snd (coHomRedGr 68 ℤ/2 X))

  zero : {X : Pointed₀} (x : coHomRed 60 ℤ/2 X) →
    row (SqRed⁺ 60 2 x) (SqRed⁺ 60 4 x) (SqRed⁺ 61 4 (SqRed⁺ 60 1 x)) ≡ 0ₕ∙ 68
  zero {X} x = A.R.faithful 68 _ _ (pres· (snd (A.R.embed 68)) _ _
    ∙ cong₂ G._+_ (A.R.word-agrees 60 u x)
        (pres· (snd (A.R.embed 68)) _ _ ∙ cong₂ G._+_ (A.R.word-agrees 60 v x)
          (A.R.word-agrees 60 w x ∙ sym (G.+IdR _)))
    ∙ R.cancels 3 (u ∷ v ∷ w ∷ []) refl ∙ sym (pres1 (snd (A.R.embed 68))))
    where
    module A = At X
    module G = AbGroupStr (snd A.V)
    module R = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed 60) x)
    u v w : Word
    u = 6 ∷ 2 ∷ []
    v = 4 ∷ 4 ∷ []
    w = 3 ∷ 4 ∷ 1 ∷ []
