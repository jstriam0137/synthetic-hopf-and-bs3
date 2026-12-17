{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixColumnFailure where

-- With coefficients in ℤ/3 the degree-18 column is not injective.
-- This witnesses failure of connectivity of the lifted suspension.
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
open JamesWordClasses.At 4 using (linear; quadratic; cubic)
import SevenRestriction as R
import SixLetterTest as Test
import SixLetterProduct as Product
import SixLetterExtension as M
import TripleEM
import SevenColumns
import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
import WordClasses
import CoefficientShift as Shift
import OddJames as O
import SuspensionColumns as Columns

open import Cubical.HITs.Susp using (toSusp)
open import FibreCohomology using (pull)
open import TorsionSections using (Kills)
import TorsionColumns

import TripleCriterion

import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Unit using (tt)

private
  reflect-trunc : {X Y : Type₀} (f : X → Y) → ((u v : X) → f u ≡ f v → u ≡ v)
    → (x y : S.∥ X ∥₂) → S.map f x ≡ S.map f y → x ≡ y
  reflect-trunc f e = S.elim2 (λ _ _ → isProp→isSet (isPropΠ (λ _ → S.squash₂ _ _)))
    (λ x y p → Iso.inv S.PathIdTrunc₀Iso (PT.map (e x y) (Iso.fun S.PathIdTrunc₀Iso p)))
    where open import Cubical.Foundations.HLevels using (isPropΠ)

module On (h : Ω (S₊∙ 7) →∙ Ω (S₊∙ 13))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) (f g : coHomK-ptd 18 →∙ EM∙ A 18) (diff : ¬ (f ≡ g))
  (same-triples : TripleEM.On.triple A 18 ∘ fst f ≡ TripleEM.On.triple A 18 ∘ fst g)
  where
  private
    module N = R.On A
    module E = M.On A
    module Q = Summands V (S₊∙ 6) A 18
    module T = TripleEM.On A

    six : Coordinates 6 linear (EM∙ A 6)
    six = WordClasses.First.linear A 5 Test.connected linear (λ _ _ → refl)

    second : Coordinates 12 quadratic (EM∙ A 12)
    second = WordClasses.Step.raise A 5 4 linear quadratic (Shift.On.shift 6 4 A (cup 6 6))
      (Shift.On.shifts 6 4 A (cup 6 6)) (λ f w x → With.At.add A 11 f _ _) six

    abstract
      basis : Coordinates 18 (cubic ∘ fst encode) (EM∙ A 18)
      basis = transport-coordinates encode 18 cubic (EM∙ A 18)
        (WordClasses.Step.raise A 5 10 quadratic cubic (Shift.On.shift 6 10 A (cup 6 12))
          (Shift.On.shifts 6 10 A (cup 6 12)) (λ f w x → With.At.add A 17 f _ _) second)

    mixed : (coHomK-ptd 18 →∙ EM∙ A 18) ≃ S.∥ (V → S₊ 6 → EM A 18) ∥₂
    mixed = compEquiv (Shift.On.shift 6 10 A pairing , Shift.On.shifts 6 10 A pairing)
      (compEquiv (realize 12 u (S₊∙ 6 →∙ EM∙ A 18 ∙) ,
        subst (Coordinates 12 u) (sym (With.sphere A 6 12)) N.twelve)
        (S.map Q.forget , Q.mixed (N.away 1 5 5 refl)))
      where
      pairing = cup 6 12

    t : U → typ (coHomK-ptd 18)
    t = cubic ∘ fst encode
    times : S.∥ (U → EM A 18) ∥₂ → S.∥ (U → EM A 18) ∥₂
    times = S.map (λ (f : U → EM A 18) x → T.triple 18 (f x))
    product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (fst h w)) ∣₂
      ≡ S.∣ (λ w → t w +ₖ (t w +ₖ t w)) ∣₂
    product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
      ∙ cong (S.map (_∘ fst encode)) Product.mixed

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

      square : (f : coHomK-ptd 18 →∙ EM∙ A 18) →
        C.column 18 (fst mixed f) ≡ times (realize 18 t (EM∙ A 18) f)
      square f = cong S.∣_∣₂ (E.Product.mixed f (fst h) u)
        ∙ cong (S.map (fst f ∘_)) product
        ∙ cong S.∣_∣₂ (funExt λ x → With.At.add A 17 f (t x) (t x +ₖ t x)
          ∙ cong (Cubical.Homotopy.EilenbergMacLane.GroupStructure._+ₖ_ {G = A} {n = 18} (fst f (t x)))
            (With.At.add A 17 f (t x) (t x)))

    abstract
      same : C.column 18 (fst mixed f) ≡ C.column 18 (fst mixed g)
      same = square f ∙ cong (λ z → S.∣ z ∘ t ∣₂) same-triples ∙ sym (square g)

      different : ¬ (fst mixed f ≡ fst mixed g)
      different p = diff (sym (retEq mixed f) ∙ cong (invEq mixed) p ∙ retEq mixed g)

  module At (j : S₊ 6 → fiber (fst h) refl)
      (a : (x : S₊ 6) → fst (j x) ≡ toSusp (S₊∙ 6) x)
      (b : isConnected 3 (fiber (fst h) refl)) where
    private
      module R' = TripleCriterion.On (S₊∙ 6) V
        (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) (fst h) refl j a b A 17

    abstract
      failure : ¬ isConnected 18 (fiber j (j north))
      failure e = different (reflect-trunc (Extend.compare A 18 (fst h)) (R'.reflect e)
        (fst mixed f) (fst mixed g) same)
