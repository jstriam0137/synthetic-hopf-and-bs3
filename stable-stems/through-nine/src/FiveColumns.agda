{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveColumns where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv; isSurjection)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)
open import FiveRestriction using (V; module Extend)
open import CohomologyCoordinates using (Coordinates; realize; module With)
open import DividedCoordinates using (cup)
import DividedCoordinates as D
import NineJamesCoordinates as Next
import StemSeven.JamesReading as J
import FiveVanishNine as N
import FiveColumnsCoefficient as Coeff
import FiveColumnsExtension as M
import CoefficientShift as Shift

-- The two summands of the cohomology of X × B, computed directly on
-- representatives. If one vanishes, inclusion of the other is an equivalence.
module Summands (X : Type₀) (B : Pointed₀) (A : AbGroup ℓ-zero) (m : ℕ) where
  private
    Y = EM∙ A m
    P = X → typ B → EM A m

  include : (X → EM A m) → P
  include f x _ = f x

  forget : (X → B →∙ Y) → P
  forget f x = fst (f x)

  private
    value : P → X → EM A m
    value f x = f x (pt B)

    reconstruct : isContr S.∥ (X → B →∙ Y) ∥₂ → (f : P) → S.∣ include (value f) ∣₂ ≡ S.∣ f ∣₂
    reconstruct c f = cong (S.map project) (isContr→isProp c' S.∣ constant ∣₂ S.∣ given ∣₂)
      where
      Y' : X → Pointed₀
      Y' x = typ Y , value f x
      Q = (x : X) → B →∙ Y' x
      constant given : Q
      constant x = const∙ _ _
      given x = f x , refl
      project : Q → P
      project g x = fst (g x)
      c' : isContr S.∥ Q ∥₂
      c' = subst (λ Z → isContr S.∥ Z ∥₂)
        (λ i → (x : X) → B →∙ isHomogeneousEM {G = A} m (value f x) i) c

    mono : (u v : S.∥ (X → B →∙ Y) ∥₂) → S.map forget u ≡ S.map forget v → u ≡ v
    mono = S.elim2 (λ _ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
      λ u v e → Iso.inv S.PathIdTrunc₀Iso
        (T.map (λ p → funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} m) (funExt⁻ p x))
          (Iso.fun S.PathIdTrunc₀Iso e))

    onto : isContr S.∥ (X → EM A m) ∥₂ → isSurjection (S.map forget)
    onto c = S.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ p → S.∣ (λ x → f x , funExt⁻ p x) ∣₂ , refl)
        (Iso.fun S.PathIdTrunc₀Iso
          (isContr→isProp c S.∣ value f ∣₂ S.∣ (λ _ → pt Y) ∣₂))

  abstract
    pure : isContr S.∥ (X → B →∙ Y) ∥₂ → isEquiv (S.map include)
    pure c = isoToIsEquiv (iso (S.map include) (S.map value)
      (S.elim (λ _ → S.isSetPathImplicit) (reconstruct c))
      (S.elim (λ _ → S.isSetPathImplicit) (λ _ → refl)))

    mixed : isContr S.∥ (X → EM A m) ∥₂ → isEquiv (S.map forget)
    mixed c = isEmbedding×isSurjection→isEquiv
      (injEmbedding S.squash₂ (λ {u} {v} → mono u v) , onto c)

private
  by-coordinates : {C X Y : Type₀} (f : X → Y) (u : C → X) (v : C → Y)
    → isEquiv u → isEquiv v → ((c : C) → f (u c) ≡ v c) → isEquiv f
  by-coordinates f u v eu ev square =
    rCancelIsEquiv f u (subst isEquiv (sym (funExt square)) ev) eu

module On (h : Ω (S₊∙ 5) →∙ Ω (S₊∙ 9))
  (p : h ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 8) ∘∙ J.collapse)
  (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
  private
    module C = Coeff.On.With h p N.u N.letter A two
    module E = M.On A
    module F = N.On A
    module P = Summands V (S₊∙ 4) A 8
    module Q = Summands V (S₊∙ 4) A 12

    source : ℕ → Type₀
    source n = S.∥ (V → S₊ 4 → EM A n) ∥₂

    -- The degree-eight source is pulled back from ΩS⁹.
    pure : (coHomK-ptd 8 →∙ EM∙ A 8) ≃ source 8
    pure = compEquiv (realize 8 N.u (EM∙ A 8) , F.eight)
      (S.map P.include , P.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 4 4)) F.four))

    -- In degree twelve it is the product of this class with the S⁴ class.
    mixed : (coHomK-ptd 12 →∙ EM∙ A 12) ≃ source 12
    mixed = compEquiv (Shift.On.shift 4 6 A g , Shift.On.shifts 4 6 A g)
      (compEquiv (realize 8 N.u (S₊∙ 4 →∙ EM∙ A 12 ∙) ,
        subst (Coordinates 8 N.u) (sym (With.sphere A 4 8)) F.eight)
        (S.map Q.forget , Q.mixed F.twelve))
      where
      g = cup 4 8

  abstract
    eight : isEquiv (S.map (Extend.compare A 8 (fst h)))
    eight = by-coordinates (S.map (Extend.compare A 8 (fst h))) (fst pure) _
      (snd pure) (D.On.V₈ A)
      (λ f → cong S.∣_∣₂ (E.Constant.pure 8 (fst h) (fst f ∘ N.u)) ∙ C.eight f)

    twelve : isEquiv (S.map (Extend.compare A 12 (fst h)))
    twelve = by-coordinates (S.map (Extend.compare A 12 (fst h))) (fst mixed) _
      (snd mixed) (Next.On.V₁₂ A)
      (λ f → cong S.∣_∣₂ (E.Product.mixed f (fst h) N.u) ∙ C.twelve f)
