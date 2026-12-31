{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenLetterColumns where

-- For S¹⁰ the mixed class first appears in degree 30. Through
-- degree 29 the only column beyond the initial range and the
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
open import TenLetterRestriction using (U; V; encode; u; module Extend; module Domain)
import JamesWordClasses
open JamesWordClasses.At 8 using (linear; quadratic)
import TenLetterRestriction as R
import TenLetterTest as Test
import WordClasses
import CoefficientShift as Shift
import OddJames as O
import SuspensionColumns as Columns

module On (h : Ω (S₊∙ 11) →∙ Ω (S₊∙ 21))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) where
  private
    module E = Extend A 20
    module N = R.On A
    module P = Summands V (S₊∙ 10) A 20

    -- The comparison acts by ordinary pullback on constant families.
    e = Iso-EM-ΩEM+1 {G = A} 20
    collapse : (a : EM A 20) (x : S₊ 11) → E.read (λ _ → a) x ≡ 0ₖ {G = A} 21
    collapse a north = refl
    collapse a south = sym (Iso.fun e a)
    collapse a (merid x i) j = Iso.fun e a (i ∧ ~ j)

    abstract
      constant : (a : EM A 20) (w : U) → E.extend (λ _ → a) w ≡ a
      constant a w = cong (Iso.inv e)
        (cong (_∙ Iso.fun e a) (λ i j → collapse a (w j) i) ∙ sym (lUnit _)) ∙ Iso.ret e a

    pure : (coHomK-ptd 20 →∙ EM∙ A 20) ≃ S.∥ (V → S₊ 10 → EM A 20) ∥₂
    pure = compEquiv (realize 20 u (EM∙ A 20) , N.twenty)
      (S.map P.include , P.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 10 10)) N.ten))

    ten : Coordinates 10 linear (EM∙ A 10)
    ten = WordClasses.First.linear A 9 Test.connected linear (λ _ _ → refl)

    second : Coordinates 20 quadratic (EM∙ A 20)
    second = WordClasses.Step.raise A 9 8 linear quadratic (Shift.On.shift 10 8 A (cup 10 10))
      (Shift.On.shifts 10 8 A (cup 10 10)) (λ f w x → With.At.add A 19 f _ _) ten

    abstract
      basis : Coordinates 20 (quadratic ∘ fst encode) (EM∙ A 20)
      basis = transport-coordinates encode 20 quadratic (EM∙ A 20) second

    module C = Columns.For.On (S₊∙ 10) V
      (isConnectedSubtr 3 18 (isConnectedPath 21 (sphereConnected 21) _ _)) (fst h) A
    module I = C.Initial 18 (isConnectedσ 9 {A = S₊∙ 10} (sphereConnected 10))
      (isConnectedSubtr 20 1 (isConnectedPath 21 (sphereConnected 21) _ _))
    module D = Domain.On A

    off : (n : ℕ) → isContr (N.H (10 + n)) → isContr (N.H n)
      → isContr (D.H (10 + n)) → isEquiv (C.column (10 + n))
    off n a b = C.vanishing (10 + n) a (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (O.On.sphere A 10 n)) b)

    abstract
      first : C.Below 19
      first = I.through , off 9 (N.away 0 18 0 refl) (N.away 0 8 10 refl) (D.away 1 8 0 refl)

      square : (f : coHomK-ptd 20 →∙ EM∙ A 20) →
        C.column 20 (fst pure f) ≡ realize 20 (quadratic ∘ fst encode) (EM∙ A 20) f
      square f = cong S.∣_∣₂ (funExt λ w → constant (fst f (u (fst h w))) w)
        ∙ cong (S.map (fst f ∘_)) p

  abstract
    twenty : isEquiv (C.column 20)
    twenty = rCancelIsEquiv (C.column 20) (fst pure)
      (subst isEquiv (sym (funExt square)) basis) (snd pure)

    below : C.Below 29
    below = ((((((((((first , twenty) ,
        off 11 (N.away 1 0 18 refl) (N.away 0 10 8 refl) (D.away 2 0 8 refl)) ,
        off 12 (N.away 1 1 17 refl) (N.away 0 11 7 refl) (D.away 2 1 7 refl)) ,
        off 13 (N.away 1 2 16 refl) (N.away 0 12 6 refl) (D.away 2 2 6 refl)) ,
        off 14 (N.away 1 3 15 refl) (N.away 0 13 5 refl) (D.away 2 3 5 refl)) ,
        off 15 (N.away 1 4 14 refl) (N.away 0 14 4 refl) (D.away 2 4 4 refl)) ,
        off 16 (N.away 1 5 13 refl) (N.away 0 15 3 refl) (D.away 2 5 3 refl)) ,
        off 17 (N.away 1 6 12 refl) (N.away 0 16 2 refl) (D.away 2 6 2 refl)) ,
        off 18 (N.away 1 7 11 refl) (N.away 0 17 1 refl) (D.away 2 7 1 refl)) ,
        off 19 (N.away 1 8 10 refl) (N.away 0 18 0 refl) (D.away 2 8 0 refl))

    embedding : isEmbedding (Extend.compare A 29 (fst h))
    embedding = C.embedding 29 below
