{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseCycleUpperBound where

-- Transfer the sparse support computation to the kernel and actual
-- quotient of any short complex with the specified checked row reads.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.FinSet using (isFinSet)
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Relation.Nullary using (Discrete; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ScalarCycleQuotientBound as Quot
import HopfInvariantOne.Algebra.SparseLabelKernel as Kernel
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Comparison.Homology as HC

module Construction (I : Type₀) (disc : Discrete I) (finite : isFinSet I)
  (label : I → T.Label) (inj : (i j : I) → label i ≡ label j → i ≡ j)
  (no-neighbours : (i : I) → ¬ (label i ≡ T.neighbours)) where
  module K = Kernel.Construction I disc finite label inj no-neighbours
  module In (C : HC.ShortComplex ℓ-zero)
    (e : AbGroupEquiv K.V.Total (HC.ShortComplex.Middle C)) where
    module H = HC.Construction C
    private
      forget : AbGroupHom H.Cycles (HC.ShortComplex.Middle C)
      forget .fst = fst
      forget .snd = makeIsGroupHom λ _ _ → refl
    coordinates : AbGroupHom H.Cycles K.V.Total
    coordinates = compGroupHom forget (GroupEquiv→GroupHom (invGroupEquiv e))
    private
      reflects : (x y : H.Cycles .fst) → coordinates .fst x ≡ coordinates .fst y → x ≡ y
      reflects x y h = H.cycle≡ (sym (secEq (e .fst) (x .fst)) ∙ cong (e .fst .fst) h ∙ secEq (e .fst) (y .fst))
    module Result (silent : (x : H.Cycles .fst) → K.Silent (coordinates .fst x)) where
      indicator : AbGroupHom H.Cycles AC.Scalars
      indicator = compGroupHom coordinates K.Square.F.read
      separates : (x y : H.Cycles .fst) → indicator .fst x ≡ indicator .fst y → x ≡ y
      separates x y h = reflects x y (K.equal (coordinates .fst x) (coordinates .fst y) (silent x) (silent y) h)
      unique-nonzero : (x y : H.Homology .fst) → ¬ (x ≡ H.Hg.0g) → ¬ (y ≡ H.Hg.0g) → x ≡ y
      unique-nonzero = Quot.Construction.Detected.unique-nonzero C indicator separates
      outside : ((i : I) → ¬ (label i ≡ T.square)) → (z : H.Homology .fst) → z ≡ H.Hg.0g
      outside absent = Quot.Construction.quotient-zero C λ x →
        reflects x H.Zg.0g (K.outside-square absent (coordinates .fst x) (silent x) ∙ sym (IsGroupHom.pres1 (coordinates .snd)))
