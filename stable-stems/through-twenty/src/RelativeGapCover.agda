{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RelativeGapCover where

-- A cohomological gap in the target upgrades the range of
-- surjectivity of a connected map. The cofiber has a single
-- relevant homotopy group after truncation, so the gap kills
-- its obstruction to lifting.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero; +-comm)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isSurjective)
open import HopfKernel.AttachmentKernel using (post-injective)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
open import CellObstruction using (Null; pointed)
import FibreConeExcision

module At (n : ℕ) {A B : Pointed₀} (cA : isConnected 5 (typ A))
  (h : A →∙ B) (ch : isConnectedFun (5 + n) (fst h))
  (vanish : (G : AbGroup ℓ-zero) (f : typ B → EM G (5 + n)) → Null f) where
  private
    index : 4 + (2 + n) ≡ suc (4 + n) + 1
    index = sym (+-suc (5 + n) 0 ∙ cong suc (+-zero (5 + n)))
    module C = FibreConeExcision.Attachment (4 + n) 4 (2 + n) index cA h
      (isConnectedFunSubtr (3 + n) 2 _ ch)
    open C using (Y; j)
    Z : Pointed₀
    Z = Tr.hLevelTrunc (7 + n) (typ Y) , Tr.∣ pt Y ∣ₕ
    t : Y →∙ Z
    t = Tr.∣_∣ₕ , refl
    ct : isConnectedFun (7 + n) (fst t)
    ct = elim.isConnectedPrecompose (fst t) (7 + n) (λ D → Tr.elim (λ x → snd (D x)) , λ _ → refl)
    cZ : isConnected (6 + n) (typ Z)
    cZ = isConnectedFun→isConnected (6 + n) (isConnectedFunCancel (fst t) (λ _ → tt) (5 + n)
      (isConnectedFunSubtr (5 + n) 2 (fst t) ct)
      (isConnected→isConnectedFun (6 + n) (isConnectedCofib (4 + n) ch)))
    model = connected-truncated-model (3 + n) Z cZ (Tr.isOfHLevelTrunc (7 + n))
    zero : (f : typ B → typ Z) → Null f
    zero = subst (λ W → (f : typ B → W) → Null f) (ua (fst (snd model))) (vanish (fst model))

    abstract
      trivial : (x : π' (5 + n) B) → isInKer (π'∘∙Hom (4 + n) j) x
      trivial = S.elim (λ _ → S.isSetPathImplicit) λ u →
        post-injective (4 + n) t (subst (λ k → isConnectedFun k (fst t)) (+-comm 2 (5 + n)) ct) _
          (pointed (t ∘∙ (j ∘∙ u))
          (T.map (λ { (z , p) → z , cong (_∘ fst u) p }) (zero (fst t ∘ fst j))))

  abstract
    onto : isSurjective (π'∘∙Hom (4 + n) h)
    onto x = C.kernel x (trivial x)
