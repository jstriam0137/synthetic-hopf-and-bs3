{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimUnique where

-- A free middle homotopy is unique up to connected component if
-- π₁ and the next sphere group of its target both vanish.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv; isoFunInjective)
open import Cubical.Foundations.Path using (congPathIso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Group.Base using (∙Π; -Π; ∙Π-lCancel; ∙Π-rCancel; ∙Π-assoc; ∙Π-lUnit)
import Cubical.HITs.Truncation as Tr
open import HigherStems.TodaNullVariation using (module Adjunct)

module For (m : ℕ) (Z : Pointed₀) (c : isConnected 3 (typ Z))
  (zero : isContr (fst (π'Gr (suc m) Z))) where
  private
    X = S₊∙ (suc m)
    M = X →∙ Z
    module A = Adjunct X Z
    Same : M → M → Type₀
    Same f g = (a b : f ≡ g) → T.∥ a ≡ b ∥₁

    abstract
      at-zero : (f : M) → Same f (const∙ _ _)
      at-zero f p q = T.map (λ r → rUnit p ∙ cong (p ∙_) (sym r)
          ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q))
        (A.null-loop (sym p ∙ q) (isContr→isProp zero _ _))

      same : (f g : M) → Same f g
      same f g p q = T.map (isoFunInjective (congPathIso (λ _ → isoToEquiv u)) p q)
        (subst (Same (∙Π (-Π g) f)) (sym (∙Π-lCancel g)) (at-zero _)
          (cong (∙Π (-Π g)) p) (cong (∙Π (-Π g)) q))
        where
        u : Iso M M
        u = iso (∙Π (-Π g)) (∙Π g) (λ t → ∙Π-assoc (-Π g) g t
           ∙ cong (λ z → ∙Π z t) (∙Π-lCancel g) ∙ ∙Π-lUnit t)
          (λ t → ∙Π-assoc g (-Π g) t ∙ cong (λ z → ∙Π z t) (∙Π-rCancel g) ∙ ∙Π-lUnit t)

    lifting : (f g : M) (p : fst f ≡ fst g) → T.∥ PathP (λ i → p i (pt X) ≡ pt Z) (snd f) (snd g) ∥₁
    lifting f g p = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPathP 1 {A = λ i → p i (pt X) ≡ pt Z}
      (isConnectedPath 2 c _ _) (snd f) (snd g)))

  abstract
    unique : (f g : M) (p q : fst f ≡ fst g) → T.∥ p ≡ q ∥₁
    unique f g p q = T.rec2 T.squash₁ (λ u v →
      T.map (cong (cong fst)) (same f g (ΣPathP (p , u)) (ΣPathP (q , v))))
      (lifting f g p) (lifting f g q)
