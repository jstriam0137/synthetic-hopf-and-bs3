{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightBinaryColumns where

-- The third James column acts by multiplication by three.
-- Over coefficients killed by two, this carries the comparison
-- through to the next possible nonzero column, degree 32.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
open import DividedCoordinates using (cup)
open import FiveColumns using (module Summands)
open import EightLetterRestriction using (U; V; encode; u; module Extend; module Domain)
import JamesWordClasses
open JamesWordClasses.At 6 using (linear; quadratic; cubic)
import EightLetterRestriction as R
import EightLetterTest as Test
import EightLetterProduct as Product
import EightLetterExtension as M
import EightLetterColumns
import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
import WordClasses
import CoefficientShift as Shift
import OddJames as O
import SuspensionColumns as Columns

import ChangeCoefficients as Change
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)

module On (h : Ω (S₊∙ 9) →∙ Ω (S₊∙ 17))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
  private
    module N = R.On A
    module E = M.On A
    module Q = Summands V (S₊∙ 8) A 24
    K = AbGroup→Group (H.coHomGr 24 A U)
    module B = GroupStr (snd K)

    eight : Coordinates 8 linear (EM∙ A 8)
    eight = WordClasses.First.linear A 7 Test.connected linear (λ _ _ → refl)

    second : Coordinates 16 quadratic (EM∙ A 16)
    second = WordClasses.Step.raise A 7 6 linear quadratic (Shift.On.shift 8 6 A (cup 8 8))
      (Shift.On.shifts 8 6 A (cup 8 8)) (λ f w x → With.At.add A 15 f _ _) eight

    abstract
      basis : Coordinates 24 (cubic ∘ fst encode) (EM∙ A 24)
      basis = transport-coordinates encode 24 cubic (EM∙ A 24)
        (WordClasses.Step.raise A 7 14 quadratic cubic (Shift.On.shift 8 14 A (cup 8 16))
          (Shift.On.shifts 8 14 A (cup 8 16)) (λ f w x → With.At.add A 23 f _ _) second)

    mixed : (coHomK-ptd 24 →∙ EM∙ A 24) ≃ S.∥ (V → S₊ 8 → EM A 24) ∥₂
    mixed = compEquiv (Shift.On.shift 8 14 A g , Shift.On.shifts 8 14 A g)
      (compEquiv (realize 16 u (S₊∙ 8 →∙ EM∙ A 24 ∙) ,
        subst (Coordinates 16 u) (sym (With.sphere A 8 16)) N.sixteen)
        (S.map Q.forget , Q.mixed (N.away 1 7 7 refl)))
      where
      g = cup 8 16

    t : U → typ (coHomK-ptd 24)
    t = cubic ∘ fst encode
    times : S.∥ (U → EM A 24) ∥₂ → S.∥ (U → EM A 24) ∥₂
    times x = x B.· (x B.· x)
    product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (fst h w)) ∣₂
      ≡ S.∣ (λ w → t w +ₖ (t w +ₖ t w)) ∣₂
    product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
      ∙ cong (S.map (_∘ fst encode)) Product.mixed

    module C = Columns.For.On (S₊∙ 8) V
      (isConnectedSubtr 3 14 (isConnectedPath 17 (sphereConnected 17) _ _)) (fst h) A
    abstract
      square : (f : coHomK-ptd 24 →∙ EM∙ A 24) →
        C.column 24 (fst mixed f) ≡ times (realize 24 t (EM∙ A 24) f)
      square f = cong S.∣_∣₂ (E.Product.mixed f (fst h) u)
        ∙ cong (S.map (fst f ∘_)) product
        ∙ cong S.∣_∣₂ (funExt λ x → With.At.add A 23 f (t x) (t x +ₖ t x)
          ∙ cong (Cubical.Homotopy.EilenbergMacLane.GroupStructure._+ₖ_ {G = A} {n = 24} (fst f (t x)))
            (With.At.add A 23 f (t x) (t x)))

      odd : (x : fst K) → times x ≡ x
      odd x = cong (x B.·_) (Change.On.ModTwo.double A 23 two U x) ∙ B.·IdR x

      formula : (f : coHomK-ptd 24 →∙ EM∙ A 24) →
        C.column 24 (fst mixed f) ≡ realize 24 t (EM∙ A 24) f
      formula f = square f ∙ odd (realize 24 t (EM∙ A 24) f)

      twenty-four : isEquiv (C.column 24)
      twenty-four = rCancelIsEquiv (C.column 24) (fst mixed)
        (subst isEquiv (sym (funExt formula)) basis) (snd mixed)

    module D = Domain.On A
    off : (n : ℕ) → isContr (N.H (8 + n)) → isContr (N.H n)
      → isContr (D.H (8 + n)) → isEquiv (C.column (8 + n))
    off n a b = C.vanishing (8 + n) a (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (O.On.sphere A 8 n)) b)

  abstract
    columns : C.Below 31
    columns = ((((((((EightLetterColumns.On.below h p A , twenty-four) ,
      off 17 (N.away 1 8 6 refl) (N.away 1 0 14 refl) (D.away 3 0 6 refl)) ,
      off 18 (N.away 1 9 5 refl) (N.away 1 1 13 refl) (D.away 3 1 5 refl)) ,
      off 19 (N.away 1 10 4 refl) (N.away 1 2 12 refl) (D.away 3 2 4 refl)) ,
      off 20 (N.away 1 11 3 refl) (N.away 1 3 11 refl) (D.away 3 3 3 refl)) ,
      off 21 (N.away 1 12 2 refl) (N.away 1 4 10 refl) (D.away 3 4 2 refl)) ,
      off 22 (N.away 1 13 1 refl) (N.away 1 5 9 refl) (D.away 3 5 1 refl)) ,
      off 23 (N.away 1 14 0 refl) (N.away 1 6 8 refl) (D.away 3 6 0 refl))

    embedding : isEmbedding (Extend.compare A 31 (fst h))
    embedding = C.embedding 31 columns
