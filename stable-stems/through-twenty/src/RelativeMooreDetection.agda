{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RelativeMooreDetection where

-- Raise the connectivity of a cofiber by testing the next cohomology
-- of the target alone, above the dimension of the attaching space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import CellObstruction using (Null)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)

module At {A X : Pointed₀} (f : A →∙ X) (n : ℕ) (dim : Dimension ℓ-zero n (typ A))
  (c : isConnected (3 + n) (P.cofib (fst f)))
  (quiet : (D : AbGroup ℓ-zero) → (g : typ X → EM D (2 + n)) → Null g) where
  private
    C = P.cofib∙ (fst f)
    Y = Tr.hLevelTrunc∙ (4 + n) C
    t : C →∙ Y
    t = Tr.∣_∣ₕ , refl
    cy : isConnected (3 + n) (typ Y)
    cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso (3 + n) 1)) c
    model = connected-truncated-model n Y cy (Tr.isOfHLevelTrunc (4 + n))
    e = fst (snd model)
    rest : Null (fst t ∘ P.inr)
    rest = T.map (λ { (z , l) → fst e z , funExt λ x →
      sym (secEq e _) ∙ cong (fst e) (funExt⁻ l x) })
      (quiet (fst model) (invEq e ∘ fst t ∘ P.inr))

    module Extend (z : typ Y) (φ : (x : typ X) → fst t (P.inr x) ≡ z) where
      k = cong (fst t) (P.push (pt A)) ∙ φ (fst f (pt A))
      Gap : typ A → Type₀
      Gap a = PathP (λ i → fst t (P.push a i) ≡ z) k (φ (fst f a))
      patch : T.∥ ((a : typ A) → Gap a) ∥₁
      patch = dim Gap (λ a → isConnectedPathP (1 + n)
        {A = λ i → fst t (P.push a i) ≡ z} (isConnectedPath (2 + n) cy _ _) _ _)
      complete : ((a : typ A) → Gap a) → (y : typ C) → fst t y ≡ z
      complete p (P.inl _) = k
      complete p (P.inr x) = φ x
      complete p (P.push a i) = p a i
      contract : isContr (typ Y)
      contract = T.rec isPropIsContr (λ p → z , Tr.elim
        (λ y → isOfHLevelPath (4 + n) (Tr.isOfHLevelTrunc (4 + n)) z y)
        (λ x → sym (complete p x))) patch

  abstract
    rise : isConnected (4 + n) (typ C)
    rise = T.rec isPropIsContr (λ { (z , φ) → Extend.contract z (funExt⁻ φ) }) rest
