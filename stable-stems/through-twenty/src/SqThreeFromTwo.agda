{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SqThreeFromTwo where

-- The Adem relation Sq¹ Sq² = Sq³, used only on the kernel of Sq².
-- The two sums of degrees need not be identified by transport.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
import HopfInvariantOne.Algebra.AdemWordCancellation as Check
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
open IsGroupHom using (pres1)

abstract
  third : {X : Pointed₀} (n : ℕ) (x : coHomRed n ℤ/2 X) →
    SqRed⁺ n 2 x ≡ 0ₕ∙ (n + 2) → SqRed⁺ n 3 x ≡ 0ₕ∙ (n + 3)
  third {X} n x p = E.faithful (n + 3) _ _
    (E.word-agrees n (3 ∷ []) x ∙ sym (A.+IdR _)
    ∙ cong (C.value (3 ∷ []) A.+_) (sym tail-zero)
    ∙ C.cancels 3 ((3 ∷ []) ∷ (1 ∷ 2 ∷ []) ∷ []) refl
    ∙ sym (pres1 (E.embed (n + 3) .snd)))
    where
    module E = Reduced.At X
    module U = Total.Construction (typ X)
    module A = AbGroupStr (U.total .snd)
    module C = Check.At.With U.total (Adem.Construction.action (typ X))
      (Exp.At.double-zero (typ X)) (E.embed n .fst x)
    tail-zero : C.read ((1 ∷ 2 ∷ []) ∷ []) ≡ A.0g
    tail-zero = A.+IdR _ ∙ sym (E.word-agrees n (1 ∷ 2 ∷ []) x)
      ∙ cong (E.embed ((n + 2) + 1) .fst) (cong (SqRed⁺ (n + 2) 1) p
        ∙ pres1 (SqRed⁺Hom {A = X} (n + 2) 1 .snd))
      ∙ pres1 (E.embed ((n + 2) + 1) .snd)
