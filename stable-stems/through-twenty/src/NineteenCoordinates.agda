{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenCoordinates where

-- Assemble the four named axes on spheres and on all sections of
-- the sphere spectrum retaining degree nineteen. Keep the 2-primary
-- coordinates first to make the earlier product calculations apply.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import ChosenCharts using (C; _⊕_)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G)
open import NineteenExactAxis using (i; j)
open import NineteenOddFactors using (module R; module I; complete)
open import PrimeTransfer using (Reduced)
import StemSeven.CoprimeSplit as CRT
import NineteenSection as Previous
import NineteenMarked as Marks
import BarSigmaChoice as Short
import TwentyCoordinates
open IsGroupHom

Model = (C 8 ⊕ C 2) ⊕ (C 11 ⊕ C 3)
module S = Stem 19
a b c d : fst Model
a = i , fzero , fzero
b = j , fzero , fzero
c = (fzero , fzero) , fone , fzero
d = (fzero , fzero) , fzero , fone

module Given (small : Reduced 3 (S.G 0)) (three : GroupEquiv (C 3) R.group) where
  odd = complete small three

  assemble : GroupEquiv Model Previous.Model
  assemble = CRT.product idGroupEquiv odd

  nineteenth-stem : (k : ℕ) → GroupEquiv Model (S.G k)
  nineteenth-stem k = compGroupEquiv assemble (Previous.sphere k)

  section : (k : ℕ) → GroupEquiv Model (G 19 k)
  section k = compGroupEquiv assemble (Previous.section k)

  thirty-nine-twenty : GroupEquiv (ℤGroup ⊕ Model) (π'Gr 38 (S₊∙ 20))
  thirty-nine-twenty = compGroupEquiv (CRT.product idGroupEquiv assemble)
    TwentyCoordinates.thirty-nine-twenty

  private
    module A = GroupStr (snd (S.G 0))
    abstract
      long : fst (fst assemble) a ≡ Previous.a
      long = ≡-× refl (pres1 (snd odd))

      short : fst (fst assemble) b ≡ Previous.b
      short = ≡-× refl (pres1 (snd odd))

      pure : (z : fst (C 11 ⊕ C 3)) →
        fst (fst (nineteenth-stem 0)) ((fzero , fzero) , z) ≡ fst (fst (fst odd) z)
      pure z = cong (A._· fst (fst (fst odd) z)) (cong fst (pres1 (snd Marks.chart))) ∙ A.·IdL _

  abstract
    first : fst (fst (nineteenth-stem 25)) a ≡ Marks.ξ
    first = cong (fst (fst (Previous.sphere 25))) long ∙ Previous.first

    second : fst (fst (nineteenth-stem 25)) b ≡ Short.σ̄
    second = cong (fst (fst (Previous.sphere 25))) short ∙ Previous.second

    third : fst (fst (nineteenth-stem 0)) c ≡ I.generator
    third = pure (fone , fzero)
      ∙ cong (A._·_ (fst (fst (fst I.chart) fone))) (cong fst (pres1 (snd three)))
      ∙ A.·IdR _ ∙ I.at-one

    fourth : fst (fst (nineteenth-stem 0)) d ≡ fst (fst (fst three) fone)
    fourth = pure (fzero , fone)
      ∙ cong (A._· fst (fst (fst three) fone)) (cong fst (pres1 (snd I.chart)))
      ∙ A.·IdL _

    section-ξ : (k : ℕ) → fst (fst (section k)) a ≡ Previous.At.ξ k
    section-ξ k = cong (fst (fst (Previous.section k))) long

    section-σ̄ : (k : ℕ) → fst (fst (section k)) b ≡ Previous.At.σ̄ k
    section-σ̄ k = cong (fst (fst (Previous.section k))) short

    lift : (x : fst Model) → fst (fst thirty-nine-twenty) (pos 0 , x) ≡
      fst TwentyCoordinates.lift (fst (fst (nineteenth-stem 0)) x)
    lift x = TwentyCoordinates.normalized (fst (fst assemble) x)
