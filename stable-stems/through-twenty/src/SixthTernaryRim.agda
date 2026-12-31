{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthTernaryRim where

-- A detector modulo three on π₂₄(J₂(S⁶)). The boundary of a
-- product factors through the kernel of π₁₆(R) → π₁₆(S⁶).
-- This kernel is divisible by three, so the detector vanishes
-- on all product corrections.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; isEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; suspFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PrimaryHeight using (cancel)
open import ChosenCharts using (C)
open import SixthRimBase using (module M)
open import SixthRimSection using (H; p; j; fold)
open import SixthRimReadout using (F; K; D; E; module On)
import StemSeven.EtaPre as Pre
open S using (∣_∣₂)
open IsGroupHom

J₂ = π'Gr 23 M.stage
L = π'Gr 16 M.stage
Axis = S₊∙ 16 →∙ M.Q.fib
Z₀ = S₊∙ 23 →∙ S₊∙ 16
shift = suspMapπ'Hom {A = S₊∙ 15} 21

module Given
  (δ : GroupHom J₂ F) (δ₀ : GroupHom L H)
  (natural : (a : S₊∙ 22 →∙ S₊∙ 15) (x : fst L) →
    fst δ (fst (Pre.With.At.by (suspMap 21 a) M.stage) x)
    ≡ fst (Pre.With.At.by a M.Q.fib) (fst δ₀ x))
  (zero : (x : fst L) → isInKer p (fst δ₀ x))
  (divide : (x : fst H) → isInKer p x → T.∥ Σ[ y ∈ fst H ] pos 3 ℤ[ H ]· y ≡ x ∥₁)
  (e : GroupEquiv (C 240) K) (step : isEquiv (fst E))
  (onto : isSurjective shift) (base : fold north ≡ north) where
  module A = Chart 239 K e
  module B = Chart 239 D (compGroupEquiv e ((fst E , step) , snd E))
  private module R = On base
  σ = A.generator
  α = pos 80 ℤ[ K ]· σ
  s = Torsion.scale D (π'-comm 22 {A = S₊∙ 17}) 80
  test = compGroupHom R.read s
  f = compGroupHom δ test

  abstract
    order : Period 3 K α
    order = sym (multiply K σ 3 80) ∙ A.period σ

    three : (x : fst F) → Period 3 D (fst test x)
    three x = sym (multiply D (fst R.read x) 3 80) ∙ B.period _

    small : (x : fst J₂) → Period 3 D (fst f x)
    small x = three (fst δ x)

    axis : (v : Axis) → fold ∘ suspFun (fst (j ∘∙ v)) ≡ idfun _ →
      ¬ isInKer test (fst (π'∘∙Hom 22 v) α)
    axis v e k = snotz (A.detect 80
      (cancel {K} 3 80 (inverse 3 80 2 53 refl) α order (sym (retEq E' _)
        ∙ cong (invEq E') (homPresℤ· E α (pos 80)
          ∙ cong (fst s) (sym (R.section v e α)) ∙ k ∙ sym (pres1 (snd E)))
        ∙ retEq E' _)))
      where
      E' : fst K Cubical.Foundations.Equiv.≃ fst D
      E' = fst E , step

    product : (a : S₊∙ 22 →∙ S₊∙ 15) (x : fst L) →
      isInKer f (fst (Pre.With.At.by (suspMap 21 a) M.stage) x)
    product a x = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (fst test)
      (natural a x ∙ cong (fst b) (sym t) ∙ homPresℤ· b v (pos 3))
      ∙ homPresℤ· test _ (pos 3) ∙ three _ }) (divide _ (zero x))
      where
      b : GroupHom H F
      b = Pre.With.At.by a M.Q.fib

    products : (z : Z₀) (x : fst L) → isInKer f (fst (Pre.With.At.by z M.stage) x)
    products z x = T.rec (S.squash₂ _ _) (λ { (v , t) → all v t }) (onto ∣ z ∣₂)
      where
      join : fst K → fst J₂
      join = S.rec S.squash₂ (λ a → fst (Pre.With.At.by a M.stage) x)
      all : (u : π' 22 (S₊∙ 15)) → fst shift u ≡ ∣ z ∣₂ →
        isInKer f (fst (Pre.With.At.by z M.stage) x)
      all = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
        λ a t → cong (fst f) (sym (cong join t)) ∙ product a x
