{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenCoordinates where

-- Normalize the free summand by H = 2 and the torsion summand by H = 0.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int using (pos)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquivDirProd; compGroupEquiv; idGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import SeventeenCritical using (H; first; first-invariant; absolute; module W; parity; double)
import CriticalSection
import SeventeenMarked as M

open CriticalSection.At first H W.E W.square absolute parity W.square-suspends-to-zero
  W.kernel→multiple first-invariant double public

thirty-five-eighteen : GroupEquiv (DirProd ℤGroup M.Four) (π'Gr 34 (S₊∙ 18))
thirty-five-eighteen = compGroupEquiv (GroupEquivDirProd idGroupEquiv (M.stable 0))
  (invGroupEquiv coordinates)

abstract
  normalized : (x : fst M.Four) →
    fst (fst thirty-five-eighteen) (pos 0 , x) ≡ fst lift (fst (fst (M.stable 0)) x)
  normalized x = cong (fst (fst (invGroupEquiv coordinates))) (sym (section-point _))
    ∙ retEq (fst coordinates) _

  positive : fst H free ≡ pos 2
  positive = free-H
