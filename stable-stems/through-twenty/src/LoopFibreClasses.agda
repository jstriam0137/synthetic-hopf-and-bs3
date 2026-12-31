{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopFibreClasses where

-- The two relevant exactness steps on pointed classes out of an
-- arbitrary source. In particular this works on a Moore space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; assoc; rCancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary; projection)
open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)
open import HopfInvariantOne.Geometry.FiberSequence using (module FiberSequence)
open import SuspendedClasses using (pointed)
open ST using (∣_∣₂)

module _ {X Y Z : Pointed₀} (f : X →∙ Y) where
  module LiftMap (t : Z →∙ X) (p : f ∘∙ t ≡ const∙ Z Y) where
    h = funExt∙⁻ p

    w : Z →∙ fiber∙ f
    fst w z = fst t z , fst h z
    snd w = ΣPathP (snd t , subst
      (λ r → PathP (λ i → fst f (snd t i) ≡ pt Y) r (snd f))
      (sym (snd h ∙ sym (rUnit _)))
      (λ i → compPath-filler' (cong (fst f) (snd t)) (snd f) (~ i)))

    projects : projection f ∘∙ w ≡ t
    projects = ΣPathP (refl , sym (rUnit (snd t)))

  abstract
    put : (t : Z →∙ X) → ∣ f ∘∙ t ∣₂ ≡ ∣ const∙ Z Y ∣₂ →
      T.∥ Σ[ w ∈ (Z →∙ fiber∙ f) ] ∣ projection f ∘∙ w ∣₂ ≡ ∣ t ∣₂ ∥₁
    put t p = T.map (λ q → LiftMap.w t q , cong ∣_∣₂ (LiftMap.projects t q))
      (Iso.fun ST.PathIdTrunc₀Iso p)

module _ {X Y : Pointed₀} (f : X →∙ Y) where
  abstract
    null : f ∘∙ projection f ≡ const∙ _ _
    null = funExt∙ (snd , lUnit (snd f) ∙ rUnit _)

module _ {X Y : Pointed₀} (f : X →∙ Y) where
  private
    module B = BoundaryFiber f
    e = B.canonical-equivalence
  abstract

    hit : {Z : Pointed₀} (t : Z →∙ Ω Y) → ∣ boundary f ∘∙ t ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      T.∥ Σ[ x ∈ (Z →∙ Ω X) ] ∣ Ω→ f ∘∙ x ∣₂ ≡ ∣ t ∣₂ ∥₁
    hit t p = T.map (λ { (w , q) → (≃∙map e ∘∙ w) ,
      cong ∣_∣₂ (sym (∘∙-assoc (Ω→ f) (≃∙map e) w) ∙ cong (_∘∙ w) B.projection-square)
      ∙ q }) (put (boundary f) t p)

    kills : boundary f ∘∙ Ω→ f ≡ const∙ _ _
    kills = cong (boundary f ∘∙_) (sym (∘∙-idˡ (Ω→ f)) ∙ cong (Ω→ f ∘∙_) (sym (snd (≃∙→ret/sec∙ e)))
      ∙ sym (∘∙-assoc (Ω→ f) (≃∙map e) r) ∙ cong (_∘∙ r) B.projection-square)
      ∙ sym (∘∙-assoc (boundary f) (projection (boundary f)) r)
      ∙ cong (_∘∙ r) (null (boundary f)) ∙ ΣPathP (refl , sym (rUnit refl))
      where
      r : Ω X →∙ fiber∙ (boundary f)
      r = ≃∙map (invEquiv∙ e)

  private
    r = ≃∙map (FiberSequence.fiber-loop-equiv f)
    compare : (x : typ (fiber∙ (projection f))) → fst (boundary f) (fst r x) ≡ fst x
    compare ((a , p) , s) = ΣPathP (sym s , subst
      (λ v → PathP (λ i → fst f (s (~ i)) ≡ pt Y) v p)
      (sym (assoc (snd f) (sym (snd f)) w ∙ cong (_∙ w) (rCancel (snd f)) ∙ sym (lUnit w)))
      (λ i → transport-filler (λ j → fst f (s j) ≡ pt Y) p (~ i)))
      where
      w = subst (λ u → fst f u ≡ pt Y) s p

  abstract
    factors : isConnected 3 (typ (fiber∙ f)) → {Z : Pointed₀} (t : Z →∙ fiber∙ f)
      → ∣ projection f ∘∙ t ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      T.∥ Σ[ x ∈ (Z →∙ Ω Y) ] ∣ boundary f ∘∙ x ∣₂ ≡ ∣ t ∣₂ ∥₁
    factors c t p = T.map (λ { (w , q) → (r ∘∙ w) ,
      pointed c (boundary f ∘∙ (r ∘∙ w)) (projection (projection f) ∘∙ w)
        (funExt (λ z → compare (fst w z))) ∙ q }) (put (projection f) t p)
