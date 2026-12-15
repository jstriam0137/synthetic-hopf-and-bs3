{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenColumns where

-- For S⁶ the mixed class first appears in degree 18. Through
-- degree 17 the only column beyond the initial range and the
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
open import SevenRestriction using (U; V; encode; u; module Extend; module Domain)
import JamesWordClasses
open JamesWordClasses.At 4 using (linear; quadratic)
import SevenRestriction as R
import SevenColumnsTest as Test
import WordClasses
import CoefficientShift as Shift
import OddJames as O
import SuspensionColumns as Columns

module On (h : Ω (S₊∙ 7) →∙ Ω (S₊∙ 13))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) where
  private
    module E = Extend A 12
    module N = R.On A
    module P = Summands V (S₊∙ 6) A 12

    -- The comparison acts by ordinary pullback on constant families.
    e = Iso-EM-ΩEM+1 {G = A} 12
    collapse : (a : EM A 12) (x : S₊ 7) → E.read (λ _ → a) x ≡ 0ₖ {G = A} 13
    collapse a north = refl
    collapse a south = sym (Iso.fun e a)
    collapse a (merid x i) j = Iso.fun e a (i ∧ ~ j)

    abstract
      constant : (a : EM A 12) (w : U) → E.extend (λ _ → a) w ≡ a
      constant a w = cong (Iso.inv e)
        (cong (_∙ Iso.fun e a) (λ i j → collapse a (w j) i) ∙ sym (lUnit _)) ∙ Iso.ret e a

    pure : (coHomK-ptd 12 →∙ EM∙ A 12) ≃ S.∥ (V → S₊ 6 → EM A 12) ∥₂
    pure = compEquiv (realize 12 u (EM∙ A 12) , N.twelve)
      (S.map P.include , P.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 6 6)) N.six))

    six : Coordinates 6 linear (EM∙ A 6)
    six = WordClasses.First.linear A 5 Test.connected linear (λ _ _ → refl)

    second : Coordinates 12 quadratic (EM∙ A 12)
    second = WordClasses.Step.raise A 5 4 linear quadratic (Shift.On.shift 6 4 A (cup 6 6))
      (Shift.On.shifts 6 4 A (cup 6 6)) (λ f w x → With.At.add A 11 f _ _) six

    abstract
      basis : Coordinates 12 (quadratic ∘ fst encode) (EM∙ A 12)
      basis = transport-coordinates encode 12 quadratic (EM∙ A 12) second

    module C = Columns.For.On (S₊∙ 6) V
      (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) (fst h) A
    module I = C.Initial 10 (isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6))
      (isConnectedSubtr 12 1 (isConnectedPath 13 (sphereConnected 13) _ _))
    module D = Domain.On A

    off : (n : ℕ) → isContr (N.H (6 + n)) → isContr (N.H n)
      → isContr (D.H (6 + n)) → isEquiv (C.column (6 + n))
    off n a b = C.vanishing (6 + n) a (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (O.On.sphere A 6 n)) b)

    abstract
      first : C.Below 11
      first = I.through , off 5 (N.away 0 10 0 refl) (N.away 0 4 6 refl) (D.away 1 4 0 refl)

      square : (f : coHomK-ptd 12 →∙ EM∙ A 12) →
        C.column 12 (fst pure f) ≡ realize 12 (quadratic ∘ fst encode) (EM∙ A 12) f
      square f = cong S.∣_∣₂ (funExt λ w → constant (fst f (u (fst h w))) w)
        ∙ cong (S.map (fst f ∘_)) p

  abstract
    twelve : isEquiv (C.column 12)
    twelve = rCancelIsEquiv (C.column 12) (fst pure)
      (subst isEquiv (sym (funExt square)) basis) (snd pure)

    embedding : isEmbedding (Extend.compare A 17 (fst h))
    embedding = C.embedding 17 ((((((first , twelve) ,
      off 7 (N.away 1 0 10 refl) (N.away 0 6 4 refl) (D.away 2 0 4 refl)) ,
      off 8 (N.away 1 1 9 refl) (N.away 0 7 3 refl) (D.away 2 1 3 refl)) ,
      off 9 (N.away 1 2 8 refl) (N.away 0 8 2 refl) (D.away 2 2 2 refl)) ,
      off 10 (N.away 1 3 7 refl) (N.away 0 9 1 refl) (D.away 2 3 1 refl)) ,
      off 11 (N.away 1 4 6 refl) (N.away 0 10 0 refl) (D.away 2 4 0 refl))
