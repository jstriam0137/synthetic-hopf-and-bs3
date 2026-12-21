{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenSixCyclic where

-- The binary extension is cyclic, with no choice of a lift.
-- The extension class is the Whitehead product W₆ ε.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer; Ker)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.JamesCyclicImage using (module Argument)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (two-candidates-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import CyclicStabilization using (module Composite; module Cyclic)
open import ThreeByThree using (send; Period)
open import ThirteenFive using (above)
open import ThirteenSeven using (A₇; stabilize)
open import ThirteenBinary using (δν²; bottom)
open import ThirteenJames using (Stable)
open import ThirteenComplete using (C₃; module Base)
open import ThirteenDeltaLift using (d₆; seven; killed)
open import SixthReflection using (A; E₆)
open import SixthKernelEpsilon using (wε)
import Epsilon
import SixthKernelEpsilon as K
import SixthKernelHalf as H
import ThirteenOddSpheres as Odd
open IsGroupHom

private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd A₇)
  comm = π'-comm 17 {A = S₊∙ 6}
  double = Torsion.scale A comm 2
  module Pass = Argument E₆ double SixthReflection.kernel
  module C = Chart 2 Stable Base.chart

  abstract
    zero-case : wε ≡ X.1g → isInKer double d₆
    zero-case p = K.injective p _ (homPresℤ· E₆ d₆ (pos 2)
      ∙ cong (pos 2 ℤ[ A₇ ]·_) seven ∙ ThirteenSeven.two δν² bottom)

    binary-half : (x : fst A) → fst double x ≡ wε → isInKer above x
    binary-half x p = sym (snd (inverse 3 4 1 1 refl) Stable (fst above x) (C.period _))
      ∙ cong (pos 1 ℤ[ Stable ]·_) (sym (homPresℤ· above x (pos 4))
        ∙ cong (fst above) (multiply A x 2 2 ∙ cong (fst double) p
          ∙ SixthReflection.kernel wε (K.suspended Epsilon.ε)) ∙ pres1 (snd above))
      ∙ rUnitℤ· Stable (pos 1)

    resolve : (x : fst A) → fst double x ≡ wε → fst double d₆ ≡ wε
    resolve x p = T.rec (X.is-set _ _) (Sum.rec
      (λ z → let q = sym p ∙ SixthReflection.kernel x z in zero-case q ∙ sym q)
      (λ e → Pass.transfer d₆ x (seven ∙ sym e) ∙ p))
      (ThirteenBinary.kernel (fst E₆ x) (binary-half x p))

abstract
  extension : pos 2 ℤ[ A ]· d₆ ≡ wε
  extension = T.rec (X.is-set _ _) (λ { (v , t) → resolve (fst H.by-ν v) t }) H.half

  four : Period 4 A d₆
  four = ThirteenFive.kernel d₆ killed
