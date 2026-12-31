{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenUpperClosed where

open import Cubical.Foundations.Prelude
open import FourteenTopAxes using (Live)

private module FifteenUpperPassage where
  -- The full unstable diagonal from S¹⁴ to stabilization.
  -- The equivalences use suspension itself on S¹⁴ and S¹⁵.
  open import Cubical.Foundations.Equiv using (secEq; retEq; invEq)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import SuspensionComposition using (iterate)
  open import SixteenCriticalHopf using (Even)
  open import FifteenUpperKernel using (B₁₄; B₁₅; E₁₃; E₁₄)
  open import FifteenStablePassage using (Stable; double)
  import FifteenUpperKernel as K
  import FifteenStablePassage as S

  module At (live : Live) (parity : Even) (onto : isSurjective double) where
    module Upper = S.At parity onto
    module Lower = K.At live

    open Lower public using (thirteen; fourteen; square-zero; mono; step)
    open Upper public using (fifteen; coordinates; free; free-sign; free-point; lift; section; section-point)

    through : GroupEquiv B₁₄ Stable
    through = compGroupEquiv step fifteen

    abstract
      surjects : isSurjective (iterate 27 12 4)
      surjects = compSurjective E₁₃ (iterate 28 13 3) thirteen
        (compSurjective E₁₄ double fourteen onto)

    module Charts {X : Group₀} (e : GroupEquiv X Stable) where
      twenty-nine-fourteen : GroupEquiv X B₁₄
      twenty-nine-fourteen = compGroupEquiv e (invGroupEquiv through)

      thirty-fifteen : GroupEquiv X B₁₅
      thirty-fifteen = compGroupEquiv e (invGroupEquiv fifteen)

      thirty-one-sixteen : GroupEquiv (DirProd ℤGroup X) (π'Gr 30 (S₊∙ 16))
      thirty-one-sixteen = compGroupEquiv
        (GroupEquivDirProd idGroupEquiv e) (invGroupEquiv coordinates)

      abstract
        raises : (x : fst X) →
          fst (iterate 28 13 3) (fst (fst twenty-nine-fourteen) x) ≡ fst (fst e) x
        raises x = secEq (fst through) (fst (fst e) x)

        compatible : (x : fst X) →
          fst E₁₄ (fst (fst twenty-nine-fourteen) x) ≡ fst (fst thirty-fifteen) x
        compatible x = sym (retEq (fst fifteen) _) ∙ cong (invEq (fst fifteen)) (raises x)

open import FourteenUpperComplete using (thirteen-live; eight-σ²)
import SixteenHopfParity as H

private
  abstract
    order : Live
    order q = thirteen-live (sym eight-σ² ∙ q)

open FifteenUpperPassage.At order H.parity H.double public
