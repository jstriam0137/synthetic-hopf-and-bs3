{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LoopConnecting where

-- The fibre sequence of an arbitrary map, in the same orientation as
-- LoopResidual. This choice also fixes right composition on the nose.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary; projection)
import LoopFibreClasses as F
import AdditiveAdjunction
open import LoopResidual using (natural; post)
open ST using (∣_∣₂)
open IsGroupHom

module On {A B : Pointed₀} (f : A →∙ B) (conn : isConnected 3 (typ (fiber∙ f))) (n : ℕ) where
  private
    a = fst (AdditiveAdjunction.On.At.adj A n)
    b = fst (AdditiveAdjunction.On.At.adj B n)
    d = π'∘∙Hom n (boundary f)
  δ = compGroupHom (GroupIso→GroupHom (AdditiveAdjunction.On.At.adj B n)) d
  p = π'∘∙Hom n (projection f)
  i = π'∘∙Hom (suc n) f

  abstract
    lift : (x : π' (suc n) (fiber∙ f)) → isInKer p x → isInIm δ x
    lift = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt (λ _ → T.squash₁ _ _)))
      λ x r → T.map (λ { (v , t) → Iso.inv b ∣ v ∣₂ , cong (fst d) (Iso.sec b ∣ v ∣₂) ∙ t })
        (F.factors f conn x r)

    projects : (x : π' (suc (suc n)) B) → isInKer p (fst δ x)
    projects = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (constantPointed≡ _ refl)

    killed : (x : π' (suc (suc n)) A) → isInKer δ (fst i x)
    killed x = cong (fst d) (natural n f x)
      ∙ sym (post n (boundary f) (Ω→ f) (Iso.fun a x))
      ∙ cong (λ z → fst (π'∘∙Hom n z) (Iso.fun a x)) (F.kills f)
      ∙ constant (Iso.fun a x)
      where
      constant : (v : π' (suc n) (Ω A)) → isInKer (π'∘∙Hom n (const∙ (Ω A) (fiber∙ f))) v
      constant = ST.elim (λ _ → ST.isSetPathImplicit) λ v → cong ∣_∣₂ (constantPointed≡ _ refl)

    exact : (x : π' (suc (suc n)) B) → isInKer δ x → isInIm i x
    exact = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt (λ _ → T.squash₁ _ _)))
      λ x r → T.map (λ { (v , t) → Iso.inv a ∣ v ∣₂ , sym (Iso.ret b _)
        ∙ cong (Iso.inv b) (natural n f (Iso.inv a ∣ v ∣₂) ∙ cong (fst (π'∘∙Hom n (Ω→ f))) (Iso.sec a ∣ v ∣₂) ∙ t)
        ∙ Iso.ret b ∣ x ∣₂ }) (F.hit f (AdditiveAdjunction.On.At.down B n x) r)
