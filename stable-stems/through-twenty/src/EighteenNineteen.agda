{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenNineteen where

-- The extra bit on S¹⁹ is the Whitehead square. Suspension
-- drops this bit and preserves the entire odd complement.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import BinaryFlagChart using (Bit)
open import EighteenUpperColumns using (A₁₉; E₁₉; w)
import EighteenUpperParity as P
import EighteenBinarySection as S

Model = DirProd Bit S.Model
module M = GroupStr (snd S.Model)

thirty-seven-nineteen : GroupEquiv Model A₁₉
thirty-seven-nineteen = compGroupEquiv (GroupEquivDirProd idGroupEquiv (S.sphere 0)) P.chart

abstract
  suspension : (x : fst Model) → fst E₁₉ (fst (fst thirty-seven-nineteen) x) ≡ fst (fst (S.sphere 0)) (snd x)
  suspension x = P.suspends (fst x) _

  square : fst (fst thirty-seven-nineteen) (fone , M.1g) ≡ w
  square = cong (λ z → fst (fst P.chart) (fone , z))
    (IsGroupHom.pres1 (snd (S.sphere 0))) ∙ P.square
