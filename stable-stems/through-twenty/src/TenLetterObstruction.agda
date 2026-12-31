{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenLetterObstruction where

-- Without localization, use the degree-30 column to annihilate the
-- entire kernel of restriction to the bottom sphere in degree 29.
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
open JamesWordClasses.At 8 using (linear; quadratic; cubic)
import TenLetterRestriction as R
import TenLetterTest as Test
import JamesTripleProduct
import WordExtension as M
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.GroupStructure using (_+ₕ_; rUnitₕ)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
import TripleEM
import TenLetterColumns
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

module On (h : Ω (S₊∙ 11) →∙ Ω (S₊∙ 21))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) where
  private
    module N = R.On A
    module E = M.On 8 R.letters V R.high A
    module Q = Summands V (S₊∙ 10) A 30
    module T = TripleEM.On A

    ten : Coordinates 10 linear (EM∙ A 10)
    ten = WordClasses.First.linear A 9 Test.connected linear (λ _ _ → refl)

    second : Coordinates 20 quadratic (EM∙ A 20)
    second = WordClasses.Step.raise A 9 8 linear quadratic (Shift.On.shift 10 8 A (cup 10 10))
      (Shift.On.shifts 10 8 A (cup 10 10)) (λ f w x → With.At.add A 19 f _ _) ten

    abstract
      basis : Coordinates 30 (cubic ∘ fst encode) (EM∙ A 30)
      basis = transport-coordinates encode 30 cubic (EM∙ A 30)
        (WordClasses.Step.raise A 9 18 quadratic cubic (Shift.On.shift 10 18 A (cup 10 20))
          (Shift.On.shifts 10 18 A (cup 10 20)) (λ f w x → With.At.add A 29 f _ _) second)

    mixed : (coHomK-ptd 30 →∙ EM∙ A 30) ≃ S.∥ (V → S₊ 10 → EM A 30) ∥₂
    mixed = compEquiv (Shift.On.shift 10 18 A g , Shift.On.shifts 10 18 A g)
      (compEquiv (realize 20 u (S₊∙ 10 →∙ EM∙ A 30 ∙) ,
        subst (Coordinates 20 u) (sym (With.sphere A 10 20)) N.twenty)
        (S.map Q.forget , Q.mixed (N.away 1 9 9 refl)))
      where
      g = cup 10 20

    t : U → typ (coHomK-ptd 30)
    t = cubic ∘ fst encode
    times : S.∥ (U → EM A 30) ∥₂ → S.∥ (U → EM A 30) ∥₂
    times = S.map (λ (f : U → EM A 30) x → T.triple 30 (f x))
    commute : {B : Type₀} (x y : coHom 10 B) → x ⌣ y ≡ y ⌣ x
    commute {B} x y = gradedComm-⌣ 10 10 x y
      ∙ cong (λ p → subst (λ n → coHom n B) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 10 10) refl)
      ∙ transportRefl _
    product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (fst h w)) ∣₂
      ≡ S.∣ (λ w → t w +ₖ (t w +ₖ t w)) ∣₂
    product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
      ∙ JamesTripleProduct.At.Even.third 8 commute (fst encode)
      ∙ cong (S.∣ t ∣₂ +ₕ_) (cong (S.∣ t ∣₂ +ₕ_) (rUnitₕ 30 S.∣ t ∣₂))

    module C = Columns.For.On (S₊∙ 10) V
      (isConnectedSubtr 3 18 (isConnectedPath 21 (sphereConnected 21) _ _)) (fst h) A
    abstract
      square : (f : coHomK-ptd 30 →∙ EM∙ A 30) →
        C.column 30 (fst mixed f) ≡ times (realize 30 t (EM∙ A 30) f)
      square f = cong S.∣_∣₂ (E.Product.mixed 18 (linear ∘ fst encode)
        (λ x → cong linear (R.one x) ∙ JamesWordClasses.At.one 8 x) (_⌣ₖ_ {n = 10} {m = 20})
        (⌣ₖ-0ₖ 10 20) f (u ∘ fst h))
        ∙ cong (S.map (fst f ∘_)) product
        ∙ cong S.∣_∣₂ (funExt λ x → With.At.add A 29 f (t x) (t x +ₖ t x)
          ∙ cong (Cubical.Homotopy.EilenbergMacLane.GroupStructure._+ₖ_ {G = A} {n = 30} (fst f (t x)))
            (With.At.add A 29 f (t x) (t x)))

    module J = TorsionColumns.For.Positive (S₊∙ 10) V
      (isConnectedSubtr 3 18 (isConnectedPath 21 (sphereConnected 21) _ _)) (fst h) A 28
    input = S.∥ (V → S₊ 10 → EM A 30) ∥₂
    output = S.∥ (U → EM A 30) ∥₂
    B : (coHomK-ptd 30 →∙ EM∙ A 30) ≃ output
    B = realize 30 t (EM∙ A 30) , basis
    transfer : output → input
    transfer = fst mixed ∘ invEq B
    act : (coHomK-ptd 30 →∙ EM∙ A 30) → coHomK-ptd 30 →∙ EM∙ A 30
    act f = (T.triple 30 , refl) ∘∙ f

    abstract
      image : (x : input) → transfer (C.column 30 x) ≡ S.map J.transform x
      image x = cong (transfer ∘ C.column 30) (sym (secEq mixed x)) ∙ cong transfer (square y)
        ∙ cong (fst mixed) (retEq B (act y)) ∙ cong (S.map J.transform) (secEq mixed x)
        where
        y : coHomK-ptd 30 →∙ EM∙ A 30
        y = invEq mixed x

      kernel : Kills (Extend.compare A 30 (fst h)) J.transform
      kernel f g r = Iso.fun S.PathIdTrunc₀Iso
        (sym (image S.∣ f ∣₂) ∙ cong (transfer ∘ S.∣_∣₂) r ∙ image S.∣ g ∣₂)

    module Z = J.Test (TenLetterColumns.On.below h p A) kernel

  abstract
    restriction : (j : S₊ 10 → fiber (fst h) refl)
      → ((x : S₊ 10) → fst (j x) ≡ toSusp (S₊∙ 10) x)
      → Kills (pull j (EM A 29)) (T.triple 29 ∘_)
    restriction j a = Z.restriction refl j a (E.Constant.constant 30 (pt (EM∙ A 30)))

  abstract
    -- Whenever 3 acts invertibly on the coefficients, the first
    -- mixed column is an equivalence on all cohomology classes.
    thirty : isEquiv (T.triple 0) → isEquiv (C.column 30)
    thirty unit = rCancelIsEquiv (C.column 30) (fst mixed)
      (subst isEquiv (sym (funExt square))
        (snd (compEquiv (realize 30 t (EM∙ A 30) , basis) (times , T.on-classes 30 U unit))))
      (snd mixed)
