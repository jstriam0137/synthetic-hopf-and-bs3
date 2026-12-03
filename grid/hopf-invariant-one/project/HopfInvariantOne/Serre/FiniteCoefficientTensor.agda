{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.FiniteCoefficientTensor where

-- Actual tensor description of ordinary cohomology with explicitly
-- finite F₂ coefficients.  The two independently proved coordinate
-- equivalences are composed; no basis of the base cohomology is needed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Comparison.FiniteF2Tensor as Tensor
import HopfInvariantOne.Serre.FiniteCoefficientCohomology as Coefficient

cohomology-double-zero : ∀ {ℓ} (B : Type ℓ) (n : ℕ) (x : coHom n ℤ/2 B)
  → AbGroupStr._+_ (coHomGr n ℤ/2 B .snd) x x ≡ AbGroupStr.0g (coHomGr n ℤ/2 B .snd)
cohomology-double-zero B n = ST.elim
  (λ _ → isSet→isGroupoid ST.isSetSetTrunc _ _)
  (λ f → cong ST.∣_∣₂ (funExt λ b → +ₖ≡id-ℤ/2 n (f b)))

module Construction {ℓV ℓB : Level} (V : AbGroup ℓV) (count : ℕ)
  (basis : AbGroupEquiv V (ΠAbGroup {X = Fin count} (λ _ → ℤ/2)))
  (B : Type ℓB) (n : ℕ) where

  H : AbGroup ℓB
  H = coHomGr n ℤ/2 B

  module T = Tensor.Construction H V (cohomology-double-zero B n) count basis
  module C = Coefficient.Basis V count basis B n

  tensor-equivalence : AbGroupEquiv (H ⨂ V) (coHomGr n V B)
  tensor-equivalence = compGroupEquiv T.equivalence (invGroupEquiv C.cohomology-equivalence)

  coordinate-computation : (z : (H ⨂ V) .fst) (j : Fin count)
    → Coefficient.Change.map B n (C.coordinate j) (tensor-equivalence .fst .fst z)
      ≡ T.equivalence .fst .fst z j
  coordinate-computation z j =
    sym (C.coordinate-computation (tensor-equivalence .fst .fst z) j)
    ∙ cong (λ f → f j) (secEq (C.cohomology-equivalence .fst) (T.equivalence .fst .fst z))

  pure-coordinate : (x : H .fst) (v : V .fst) (j : Fin count)
    → Coefficient.Change.map B n (C.coordinate j) (tensor-equivalence .fst .fst (x ⊗ v))
      ≡ Tensor.Scalar.scalar H (basis .fst .fst v j) x
  pure-coordinate x v j = coordinate-computation (x ⊗ v) j ∙ T.pure-coordinate x v j
