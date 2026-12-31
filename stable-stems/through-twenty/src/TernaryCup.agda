{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryCup where

-- The fundamental mixed cup, or twice that cup, detects every
-- coefficient in its top degree. The two entries have dimensions
-- d and 10. Only the diagonal case uses a double.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous→∙; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomPointedElim)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import StemSeven.TorsionTransfer using (inverse)
open import TernaryCohomology
open import TernarySuspension using (sphere)
open import DividedCoordinates using (cup)
import CoefficientShift
import CohomologyCoordinates
import OddJames
import WordDiagonal

Coefficients : ℕ → Type₀
Coefficients n = coHomK-ptd n →∙ EM∙ C n

three : Small C
three (0 , _) = refl
three (1 , _) = refl
three (2 , _) = refl
three (3 , ())

abstract
  distinct : (n : ℕ) → T.∥ Σ[ f ∈ Coefficients (suc n) ] Σ[ g ∈ Coefficients (suc n) ] ¬ (f ≡ g) ∥₁
  distinct n = choose (fst e (0 , tt)) (fst e (1 , tt))
    (λ p → Cubical.Data.Nat.znots (cong fst (isoFunInjective (equivToIso e) _ _ p)))
    where
    e : fst C ≃ H (S₊ (suc n)) (suc n) C
    e = read (sphere n) C three
    extend : S₊∙ (suc n) →∙ EM∙ C (suc n) → Coefficients (suc n)
    extend f = Tr.rec (hLevelEM C (suc n)) (fst f) , snd f
    choose : (a b : H (S₊ (suc n)) (suc n) C) → ¬ (a ≡ b) →
      T.∥ Σ[ f ∈ Coefficients (suc n) ] Σ[ g ∈ Coefficients (suc n) ] ¬ (f ≡ g) ∥₁
    choose = coHomPointedElim {G = C} n (ptSn (suc n))
      (λ _ → isPropΠ λ _ → isPropΠ λ _ → T.squash₁)
      (λ f p → coHomPointedElim {G = C} n (ptSn (suc n)) (λ _ → isPropΠ λ _ → T.squash₁)
        λ g q r → T.∣ extend (f , p) , extend (g , q) ,
          (λ s → r (cong (λ h → S.∣ (λ x → fst h Tr.∣ x ∣ₕ) ∣₂) s)) ∣₁)

module At (d : ℕ) (u : coHomK-ptd 10 ≃∙ (S₊∙ d →∙ coHomK-ptd (d + 10) ∙)) where
  m = d + 10
  P = S₊ d × S₊ 10
  Y = EM∙ C m
  v : P → coHomK m
  v t = fst (fst (fst u) Tr.∣ snd t ∣ₕ) (fst t)
  evaluate : Coefficients m → H P m C
  evaluate f = S.∣ (fst f ∘ v) ∣₂
  private module T₀ = CoefficientShift.On d 8 C using (shift; shifts)

  abstract
    injective : (f g : Coefficients m) → ¬ (f ≡ g) → ¬ (evaluate f ≡ evaluate g)
    injective f g bad p = T.rec Empty.isProp⊥ (λ r → bad (prove r)) (Iso.fun S.PathIdTrunc₀Iso p)
      where
      prove : fst f ∘ v ≡ fst g ∘ v → f ≡ g
      prove eq = isoFunInjective (equivToIso (T₀.shift u , T₀.shifts u)) f g
        (→∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousEM m))
        (funExt (Tr.elim (λ _ → isOfHLevelPath 12
          (subst (isOfHLevel 12) (sym (OddJames.On.sphere C d 10)) (hLevelEM C 10)) _ _)
          λ y → →∙Homogeneous≡ (isHomogeneousEM m) (funExt λ x → funExt⁻ eq (x , y)))))

module Mix = At 7 (cup 7 10)
module Sq = At 10 (cup 10 10)

private
  module A = WordDiagonal.On 0 (isConnectedσ 1 {A = S₊∙ 2} (sphereConnected 2)) C using (module M)
  module M = A.M.By 1
  twice : Sq.P → coHomK 20
  twice x = Sq.v x +ₖ Sq.v x

abstract
  double : (f g : Coefficients 20) → ¬ (f ≡ g) → ¬ (S.∣ fst f ∘ twice ∣₂ ≡ S.∣ fst g ∘ twice ∣₂)
  double f g d p = Sq.injective f g d
    (isoFunInjective (equivToIso (_ , M.classes 20 Sq.P 3 three (inverse 3 2 2 1 refl)))
      (Sq.evaluate f) (Sq.evaluate g) (sym (step f) ∙ p ∙ step g))
    where
    step : (a : Coefficients 20) → S.∣ fst a ∘ twice ∣₂ ≡ S.∣ M.multiple 20 ∘ fst a ∘ Sq.v ∣₂
    step a = cong S.∣_∣₂ (funExt λ t → CohomologyCoordinates.With.At.add C 19 a (Sq.v t) (Sq.v t))
