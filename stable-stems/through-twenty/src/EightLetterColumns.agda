{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterColumns where

-- For S⁸ the mixed class first appears in degree 24. Through
-- degree 23 the only column beyond the initial range and the
-- vanishing columns is the class pulled back from ΩS¹³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
open import DividedCoordinates using (cup)
open import FiveColumns using (module Summands)
open import EightLetterRestriction using (U; V; encode; u; module Extend; module Domain)
import JamesWordClasses
open JamesWordClasses.At 6 using (linear; quadratic)
import EightLetterRestriction as R
import EightLetterTest as Test
import WordClasses
import CoefficientShift as Shift
import OddJames as O
import SuspensionColumns as Columns

module On (h : Ω (S₊∙ 9) →∙ Ω (S₊∙ 17))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) where
  private
    module E = Extend A 16
    module N = R.On A
    module P = Summands V (S₊∙ 8) A 16

    -- The comparison acts by ordinary pullback on constant families.
    e = Iso-EM-ΩEM+1 {G = A} 16
    collapse : (a : EM A 16) (x : S₊ 9) → E.read (λ _ → a) x ≡ 0ₖ {G = A} 17
    collapse a north = refl
    collapse a south = sym (Iso.fun e a)
    collapse a (merid x i) j = Iso.fun e a (i ∧ ~ j)

    abstract
      constant : (a : EM A 16) (w : U) → E.extend (λ _ → a) w ≡ a
      constant a w = cong (Iso.inv e)
        (cong (_∙ Iso.fun e a) (λ i j → collapse a (w j) i) ∙ sym (lUnit _)) ∙ Iso.ret e a

    pure : (coHomK-ptd 16 →∙ EM∙ A 16) ≃ S.∥ (V → S₊ 8 → EM A 16) ∥₂
    pure = compEquiv (realize 16 u (EM∙ A 16) , N.sixteen)
      (S.map P.include , P.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 8 8)) N.eight))

    eight : Coordinates 8 linear (EM∙ A 8)
    eight = WordClasses.First.linear A 7 Test.connected linear (λ _ _ → refl)

    second : Coordinates 16 quadratic (EM∙ A 16)
    second = WordClasses.Step.raise A 7 6 linear quadratic (Shift.On.shift 8 6 A (cup 8 8))
      (Shift.On.shifts 8 6 A (cup 8 8)) (λ f w x → With.At.add A 15 f _ _) eight

    abstract
      basis : Coordinates 16 (quadratic ∘ fst encode) (EM∙ A 16)
      basis = transport-coordinates encode 16 quadratic (EM∙ A 16) second

    module C = Columns.For.On (S₊∙ 8) V
      (isConnectedSubtr 3 14 (isConnectedPath 17 (sphereConnected 17) _ _)) (fst h) A
    module I = C.Initial 14 (isConnectedσ 7 {A = S₊∙ 8} (sphereConnected 8))
      (isConnectedSubtr 16 1 (isConnectedPath 17 (sphereConnected 17) _ _))
    module D = Domain.On A

    off : (n : ℕ) → isContr (N.H (8 + n)) → isContr (N.H n)
      → isContr (D.H (8 + n)) → isEquiv (C.column (8 + n))
    off n a b = C.vanishing (8 + n) a (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (O.On.sphere A 8 n)) b)

    abstract
      first : C.Below 15
      first = I.through , off 7 (N.away 0 14 0 refl) (N.away 0 6 8 refl) (D.away 1 6 0 refl)

      square : (f : coHomK-ptd 16 →∙ EM∙ A 16) →
        C.column 16 (fst pure f) ≡ realize 16 (quadratic ∘ fst encode) (EM∙ A 16) f
      square f = cong S.∣_∣₂ (funExt λ w → constant (fst f (u (fst h w))) w)
        ∙ cong (S.map (fst f ∘_)) p

  abstract
    sixteen : isEquiv (C.column 16)
    sixteen = rCancelIsEquiv (C.column 16) (fst pure)
      (subst isEquiv (sym (funExt square)) basis) (snd pure)

    below : C.Below 23
    below = ((((((((first , sixteen) ,
        off 9 (N.away 1 0 14 refl) (N.away 0 8 6 refl) (D.away 2 0 6 refl)) ,
        off 10 (N.away 1 1 13 refl) (N.away 0 9 5 refl) (D.away 2 1 5 refl)) ,
        off 11 (N.away 1 2 12 refl) (N.away 0 10 4 refl) (D.away 2 2 4 refl)) ,
        off 12 (N.away 1 3 11 refl) (N.away 0 11 3 refl) (D.away 2 3 3 refl)) ,
        off 13 (N.away 1 4 10 refl) (N.away 0 12 2 refl) (D.away 2 4 2 refl)) ,
        off 14 (N.away 1 5 9 refl) (N.away 0 13 1 refl) (D.away 2 5 1 refl)) ,
        off 15 (N.away 1 6 8 refl) (N.away 0 14 0 refl) (D.away 2 6 0 refl))

    embedding : isEmbedding (Extend.compare A 23 (fst h))
    embedding = C.embedding 23 below
