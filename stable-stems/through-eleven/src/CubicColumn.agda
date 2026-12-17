{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicColumn where

-- The two summands of the comparison for ΩS¹³ × S⁴. A family constant
-- on S⁴ extends constantly. A product with the S⁴ generator extends
-- uniquely after currying the K(ℤ,12) factor as a pointed map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; toSusp)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; isHomogeneousEM; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import StemSeven.NineRunClass using (at-unit)
open import StemSeven.LoopPower using (linear)
open import FiveRestriction using (U)
open import SevenRestriction using (V)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
import SuspensionRestriction as R
module SR = R.On (S₊∙ 4) V
  (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _))
open SR using (module Extend)

module On (A : AbGroup ℓ-zero) where
  module Constant (n : ℕ) where
    private
      module E = Extend A n
      e = Iso-EM-ΩEM+1 {G = A} n

      collapse : (a : EM A n) (x : S₊ 5) → E.read (λ _ → a) x ≡ 0ₖ {G = A} (suc n)
      collapse a north = refl
      collapse a south = sym (Iso.fun e a)
      collapse a (merid x i) j = Iso.fun e a (i ∧ ~ j)

    abstract
      constant : (a : EM A n) (w : U) → E.extend (λ _ → a) w ≡ a
      constant a w = cong (Iso.inv e)
        (cong (_∙ Iso.fun e a) (λ i j → collapse a (w j) i) ∙ sym (lUnit _)) ∙ Iso.ret e a

      pure : (h : U → V) (g : V → EM A n) →
        E.compare h (λ v _ → g v) ≡ (λ w → g (h w))
      pure h g = funExt λ w → constant (g (h w)) w

  private
    σ = toSusp (S₊∙ 4)
    module E = Extend A 16
    Z = coHomK-ptd 12
    Y = EM∙ A 16

    below : isProp (Z →∙ EM∙ A 11)
    below u v = →∙Homogeneous≡ (isHomogeneousEM {G = A} 11) (funExt λ x →
        cong (T.rec (hLevelEM A 11) (fst u)) (isContr→isProp (isConnectedKn 11) T.∣ x ∣ₕ T.∣ pt Z ∣ₕ)
      ∙ snd u ∙ sym (snd v)
      ∙ cong (T.rec (hLevelEM A 11) (fst v)) (isContr→isProp (isConnectedKn 11) T.∣ pt Z ∣ₕ T.∣ x ∣ₕ))

    level : isOfHLevel 6 (Z →∙ Y)
    level = isOfHLevel→∙EM 15 4 (isOfHLevel→∙EM 14 3 (isOfHLevel→∙EM 13 2
      (isOfHLevel→∙EM 12 1 (isOfHLevel→∙EM 11 0 below))))

  module Product (f : coHomK-ptd 16 →∙ Y) where
    private
      multiply : coHomK 4 → Z →∙ Y
      fst (multiply x) z = fst f (x ⌣ₖ z)
      snd (multiply x) = cong (fst f) (⌣ₖ-0ₖ 4 12 x) ∙ snd f

      l r : U → Z →∙ Y
      fst (l w) z = E.extend (λ x → fst (multiply T.∣ x ∣ₕ) z) w
      snd (l w) = cong (λ g → E.extend g w) (funExt λ x → snd (multiply T.∣ x ∣ₕ))
        ∙ Constant.constant 16 (pt Y) w
      r w = multiply (linear w)

      abstract
        agree : l ≡ r
        agree = isoFunInjective (elim.isIsoPrecompose σ 6 (λ _ → (Z →∙ Y) , level)
          (isConnectedFunSubtr 6 2 σ (isConnectedσ 3 (sphereConnected 4)))) l r
          (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} 16)
            (funExt λ z → E.letter (λ y → fst (multiply T.∣ y ∣ₕ) z) x)
            ∙ cong multiply (sym (at-unit x)))

    mixed : (h : U → V) (c : V → coHomK 12) →
      E.compare h (λ v x → fst f (_⌣ₖ_ {n = 4} T.∣ x ∣ₕ (c v)))
        ≡ (λ w → fst f (linear w ⌣ₖ c (h w)))
    mixed h c = funExt λ w → cong (λ g → fst (g w) (c (h w))) agree

open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq; secEq)
open import Cubical.Data.Nat using (zero)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; rUnitₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import CohomologyCoordinates using (realize; module With)
open import DividedCoordinates using (cup)
open import FiveColumns using (module Summands)
open import FiveClasses using (encode)
open import JamesSixteen using (module Classes16)
open import JamesSixteenCoefficient using (fourth)
open import SevenRestriction using (u)
open import StemSeven.JamesPowers using (represented)
open import TorsionSections using (Kills)
import StemSeven.JamesProduct as P
import StemSeven.JamesInduction as Ind
import FourthWordPower as W
import EvenWordSquare
import SevenRestriction
import FiveClasses
import CoefficientShift as Shift
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as CG

private
  module L = EvenWordSquare.Four
  abstract
    linear-agrees : S.∣ L.linear ∣₂ ≡ S.∣ P.linear ∣₂
    linear-agrees = Ind.On.induction (S₊∙ 4) 4 L.linear P.linear refl λ a w ih →
      cong (S.∣ L.u ∘ a ∣₂ +ₕ_) ih
      where open import Cubical.ZCohomology.GroupStructure using (_+ₕ_)

quad : (A : AbGroup ℓ-zero) (n : ℕ) → EM A n → EM A n
quad A n x = add x (add x (add x x))
  where add = CG._+ₖ_ {G = A} {n}

Map = Ω (S₊∙ 5) →∙ Ω (S₊∙ 13)
Agreement : Map → Type₀
Agreement h = S.∣ u ∘ fst h ∣₂ ≡ S.∣ W.cubic ∘ fst encode ∣₂

module Coefficient (h : Map) (p : Agreement h) (A : AbGroup ℓ-zero) where
  transform : (V → S₊ 4 → EM A 16) → V → S₊ 4 → EM A 16
  transform f v x = quad A 16 (f v x)
  private
    module N = SevenRestriction.On A
    module E = On A
    module Q = Summands V (S₊∙ 4) A 16
    mixed : (coHomK-ptd 16 →∙ EM∙ A 16) ≃ S.∥ (V → S₊ 4 → EM A 16) ∥₂
    mixed = compEquiv (Shift.On.shift 4 10 A g , Shift.On.shifts 4 10 A g)
      (compEquiv (realize 12 u (S₊∙ 4 →∙ EM∙ A 16 ∙) ,
        subst (Coordinates 12 u) (sym (With.sphere A 4 12)) N.twelve)
        (S.map Q.forget , Q.mixed (N.away 1 3 7 refl)))
      where
      g = cup 4 12
      open import CohomologyCoordinates using (Coordinates)

    t = fourth
    times : S.∥ (U → EM A 16) ∥₂ → S.∥ (U → EM A 16) ∥₂
    times = S.map (λ (f : U → EM A 16) x → quad A 16 (f x))
    product : S.∣ (λ w → linear w ⌣ₖ u (fst h w)) ∣₂
      ≡ S.∣ (λ w → t w +ₖ (t w +ₖ (t w +ₖ t w))) ∣₂
    product = cong₂ _⌣_ (cong S.∣_∣₂ FiveClasses.linear ∙ cong (S.map (_∘ fst encode)) (sym linear-agrees)) p
      ∙ W.fourth (fst encode) ∙ represented 16 4 t
      ∙ cong S.∣_∣₂ (funExt λ x → cong (λ z → t x +ₖ (t x +ₖ (t x +ₖ z))) (rUnitₖ 16 (t x)))

    input = S.∥ (V → S₊ 4 → EM A 16) ∥₂
    output = S.∥ (U → EM A 16) ∥₂
    B : (coHomK-ptd 16 →∙ EM∙ A 16) ≃ output
    B = realize 16 t (EM∙ A 16) , Classes16.lower A
    transfer : output → input
    transfer = fst mixed ∘ invEq B
    act : (coHomK-ptd 16 →∙ EM∙ A 16) → coHomK-ptd 16 →∙ EM∙ A 16
    act f = (quad A 16 , refl) ∘∙ f

    C = S.map (Extend.compare A 16 (fst h))

    abstract
      square : (f : coHomK-ptd 16 →∙ EM∙ A 16) →
        C (fst mixed f) ≡ times (realize 16 t (EM∙ A 16) f)
      square f = cong S.∣_∣₂ (E.Product.mixed f (fst h) u)
        ∙ cong (S.map (fst f ∘_)) product
        ∙ cong S.∣_∣₂ (funExt λ x → With.At.add A 15 f (t x) (t x +ₖ (t x +ₖ t x))
          ∙ cong (CG._+ₖ_ {G = A} {n = 16} (fst f (t x)))
          (With.At.add A 15 f (t x) (t x +ₖ t x)
          ∙ cong (CG._+ₖ_ {G = A} {n = 16} (fst f (t x))) (With.At.add A 15 f (t x) (t x))))

      image : (x : input) → transfer (C x) ≡ S.map transform x
      image x = cong (transfer ∘ C) (sym (secEq mixed x)) ∙ cong transfer (square y)
        ∙ cong (fst mixed) (retEq B (act y)) ∙ cong (S.map transform) (secEq mixed x)
        where
        y : coHomK-ptd 16 →∙ EM∙ A 16
        y = invEq mixed x

  abstract
    kernel : Kills (Extend.compare A 16 (fst h)) transform
    kernel f g r = Iso.fun S.PathIdTrunc₀Iso
      (sym (image S.∣ f ∣₂) ∙ cong (transfer ∘ S.∣_∣₂) r ∙ image S.∣ g ∣₂)
