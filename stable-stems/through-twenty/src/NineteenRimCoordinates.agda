{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module NineteenRimCoordinates where

-- The three marked charts share the same model. Suspension
-- preserves the coordinates below S¹⁷, then drops the bit W₁₇ν.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import MarkedSixth using (sixth-stem)
open import ChosenCharts using (C; _⊕_)
open import NineteenMiddleColumns hiding (fifteen; sixteen)
open import NineteenRimParity using (wν; top; module Split; detects; stable)
open import NineteenRimHopf using (parity)
import NineteenSection as S
open IsGroupHom

Model = C 2 ⊕ S.Model
module M = GroupStr (snd S.Model)
square : fst Model
square = fone , M.1g

thirty-six-seventeen : GroupEquiv Model A₁₇
thirty-six-seventeen = compGroupEquiv (GroupEquivDirProd (sixth-stem 17) (S.sphere 25))
  (invGroupEquiv Split.equiv)

thirty-five-sixteen : GroupEquiv Model A₁₆
thirty-five-sixteen = compGroupEquiv thirty-six-seventeen (invGroupEquiv step₁₆)

thirty-four-fifteen : GroupEquiv Model A₁₅
thirty-four-fifteen = compGroupEquiv thirty-five-sixteen (invGroupEquiv step₁₅)

abstract
  fifteen : (z : fst Model) → fst E₁₅ (fst (fst thirty-four-fifteen) z) ≡ fst (fst thirty-five-sixteen) z
  fifteen z = secEq (fst step₁₅) _

  sixteen : (z : fst Model) → fst E₁₆ (fst (fst thirty-five-sixteen) z) ≡ fst (fst thirty-six-seventeen) z
  sixteen z = secEq (fst step₁₆) _

  mark : fst (fst thirty-six-seventeen) square ≡ wν
  mark = cong (invEq (fst Split.equiv))
    (≡-× (sym detects) (pres1 (snd (S.sphere 25)) ∙ sym killed))
    ∙ retEq (fst Split.equiv) wν
    where
    killed : isInKer stable wν
    killed = cong (fst (fst top)) (Seventeen.Current.killed NineteenRimParity.Cyclic.generator)
      ∙ pres1 (snd top)

  read : (z : fst Model) → fst parity (fst (fst thirty-six-seventeen) z) ≡ fst (fst (sixth-stem 17)) (fst z)
  read z = cong fst (secEq (fst Split.equiv) _)

  stabilizes : (z : fst Model) → fst stable (fst (fst thirty-six-seventeen) z) ≡ fst (fst (S.sphere 25)) (snd z)
  stabilizes z = cong snd (secEq (fst Split.equiv) _)
