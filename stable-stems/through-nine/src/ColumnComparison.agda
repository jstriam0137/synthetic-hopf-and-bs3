{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ColumnComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)
open import JamesRestriction using (U; V)
open import CohomologyCoordinates
open import DividedCoordinates using (cup)
import DividedCoordinates as D
import StemSeven.LoopPower as L
import StemSeven.RimRunClasses as James
import JamesCoefficients as Coeff
import BouquetCohomology as BC
import MixedProduct as P
import MixedExtension as M
import CoefficientShift as Shift

private
  -- Two coordinates that the comparison identifies give an equivalence.
  by-coordinates : {C X Y : Type₀} (f : X → Y) (u : C → X) (v : C → Y)
    → isEquiv u → isEquiv v → ((c : C) → f (u c) ≡ v c) → isEquiv f
  by-coordinates f u v eu ev square =
    rCancelIsEquiv f u (subst isEquiv (sym (funExt square)) ev) eu

module On (h : James.U →∙ James.V) (p : James.Agreement h)
  (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
  private
    module B = BC.On (fst h) A
    module C = Coeff.On.Coefficients h p A two
    module R = D.On A
    module F = P.Five A
    module E = M.On A

    -- The pure summand comes from projection to ΩS⁵.
    pure : (m : ℕ) (c : V → coHomK m) → Coordinates m c (EM∙ A m)
      → isEquiv (S.map (P.On.include V A m))
      → (coHomK-ptd m →∙ EM∙ A m) ≃ B.source m
    pure m c ec i = compEquiv (realize m c (EM∙ A m) , ec) (S.map (P.On.include V A m) , i)

  abstract
    four : isEquiv (B.column 4)
    four = by-coordinates (B.column 4) (fst source) _ (snd source) R.U₄
      (λ f → cong S.∣_∣₂ (E.Constant.pure 4 (fst h) (fst f ∘ L.linear)) ∙ C.degree-four f)
      where
      source : (coHomK-ptd 4 →∙ EM∙ A 4) ≃ B.source 4
      source = pure 4 L.linear R.V₄ F.pure₄

  private
    -- In the other two degrees the whole source is the sphere
    -- summand. Shift the coefficient, then forget the basepoint.
    mixed : (k : ℕ) (c : V → coHomK (2 + k)) → Coordinates (2 + k) c (EM∙ A (2 + k))
      → isEquiv (S.map (P.On.forget V A (4 + k)))
      → (coHomK-ptd (4 + k) →∙ EM∙ A (4 + k)) ≃ B.source (4 + k)
    mixed k c ec i =
      compEquiv (Shift.On.shift 2 k A g , Shift.On.shifts 2 k A g)
        (compEquiv (realize (2 + k) c (S₊∙ 2 →∙ EM∙ A (4 + k) ∙) ,
          subst (Coordinates (2 + k) c) (sym (With.sphere A 2 (2 + k))) ec)
          (S.map (P.On.forget V A (4 + k)) , i))
      where
      g = cup 2 (2 + k)

  abstract
    six : isEquiv (B.column 6)
    six = by-coordinates (B.column 6) (fst source) _ (snd source) R.U₆
      (λ f → cong S.∣_∣₂ (E.Product.mixed 3 f (fst h) L.linear) ∙ C.degree-six f)
      where
      source : (coHomK-ptd 6 →∙ EM∙ A 6) ≃ B.source 6
      source = mixed 2 L.linear R.V₄ F.mixed₆

    eight : isEquiv (B.column 8)
    eight = by-coordinates (B.column 8) (fst source) _ (snd source) R.U₈
      (λ f → cong S.∣_∣₂ (E.Constant.pure 8 (fst h) (fst f ∘ L.quadratic)) ∙ C.degree-eight f)
      where
      source : (coHomK-ptd 8 →∙ EM∙ A 8) ≃ B.source 8
      source = pure 8 L.quadratic R.V₈ F.pure₈

    ten : isEquiv (B.column 10)
    ten = by-coordinates (B.column 10) (fst source) _ (snd source) R.U₁₀
      (λ f → cong S.∣_∣₂ (E.Product.mixed 7 f (fst h) L.quadratic) ∙ C.degree-ten f)
      where
      source : (coHomK-ptd 10 →∙ EM∙ A 10) ≃ B.source 10
      source = mixed 6 L.quadratic R.V₈ F.mixed₁₀

  columns : B.Even
  columns = four , six , eight , ten
