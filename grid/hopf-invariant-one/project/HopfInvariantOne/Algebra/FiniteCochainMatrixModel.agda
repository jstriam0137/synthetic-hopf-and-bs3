{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteCochainMatrixModel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.FiniteCochainMatrixPath as P
import HopfInvariantOne.Comparison.Homology as H

module At (I M O : AbGroup ℓ-zero) (f : I .fst → M .fst) (g : M .fst → O .fst) where
  module D = P.At I M O f g
  Model : AbGroup ℓ-zero → Type₀
  Model X = Σ[ p ∈ D.S.F ] Σ[ q ∈ D.S.G ] Σ[ z ∈ D.S.Z ]
    AbGroupEquiv X (H.Construction.Homology (D.S.complex p q z))

  abstract
    pack : (X : AbGroup ℓ-zero) (C : H.ShortComplex ℓ-zero) (p : D.S.F) (q : D.S.G) (z : D.S.Z)
      → C ≡ D.S.complex p q z → AbGroupEquiv X (H.Construction.Homology C) → Model X
    pack X C p q z e u = p , q , z , subst (λ K → AbGroupEquiv X (H.Construction.Homology K)) e u

    compare : (X Y : AbGroup ℓ-zero) → Model X → Model Y → AbGroupEquiv X Y
    compare X Y (p , q , z , e) (p' , q' , z' , e') =
      P.compose X Y (D.S.complex p q z) (D.S.complex p' q' z')
        (D.path p p' q q' z z') e e'
