{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCupDifference where

-- Compatibility of the loop convention in the middle action with
-- the difference of two free tracks, including the reversed loop.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (ΩEM+1→EM; ΩEM+1→EM-gen; ΩEM+1-gen→EM-0ₖ; Iso-EM-ΩEM+1; EM→ΩEM+1-hom)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop-zero; cup-loop-equivalence)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-loop-standard)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import PointwiseAdem using (add)
import EMTrackClass
import ProbeMiddleCancellation

module At-degree (k : ℕ) where
  module D = EMTrackClass.At ℤ/2 k
  open D using (n; A; B; δ)
  module M = ProbeMiddleCancellation.Along cup-loop-equivalence cup-loop-zero using (loop; read)

  private
    abstract
      loop : {x : B} (p : x ≡ pt (K (suc n))) (v : A) → D.δ p (p ∙ cup-loop n v) ≡ v
      loop p v = cong (ΩEM+1→EM-gen n (pt (K (suc n))))
        (assoc (sym p) p (cup-loop n v) ∙ cong (_∙ cup-loop n v) (lCancel p)
          ∙ sym (lUnit (cup-loop n v)))
        ∙ ΩEM+1-gen→EM-0ₖ n (cup-loop n v)
        ∙ cong (ΩEM+1→EM n) (λ i → fst (cup-loop-standard n i) v)
        ∙ Iso.ret (Iso-EM-ΩEM+1 n) v
      twice : (v : A) → cup-loop n v ∙ cup-loop n v ≡ refl
      twice v = cong₂ _∙_ (λ i → fst (cup-loop-standard n i) v) (λ i → fst (cup-loop-standard n i) v)
        ∙ sym (EM→ΩEM+1-hom n v v)
        ∙ (λ i → fst (cup-loop-standard n (~ i)) (add n v v))
        ∙ cong (cup-loop n) (+ₖ≡id-ℤ/2 n v) ∙ cup-loop-zero n
      inverse : (v : A) → sym (cup-loop n v) ≡ cup-loop n v
      inverse v = let p = cup-loop n v in rUnit (sym p) ∙ cong (sym p ∙_) (sym (twice v))
        ∙ assoc (sym p) p p ∙ cong (_∙ p) (lCancel p) ∙ sym (lUnit p)

  abstract
    right : {x : B} (p : x ≡ pt (K (suc n))) (v : A) → δ p (p ∙ sym (cup-loop n v)) ≡ v
    right p v = cong (λ z → δ p (p ∙ z)) (inverse v) ∙ loop p v
    reads : {x : B} (p q : x ≡ pt (K (suc n))) → M.loop n p q ≡ δ p q
    reads p q = sym (right p (M.loop n p q)) ∙ cong (δ p) (M.read n p q)

  module On (X : Pointed₀) where
    open D.On X
    abstract
      adjust : {a : typ X → B} (p : Track a (λ _ → 0ₖ (suc n))) (v : X →∙ K n) →
        difference p (λ x → p x ∙ sym (cup-loop n (fst v x))) ≡ ∣ v ∣₂
      adjust p v = cong (D.class X) (funExt λ x → right (p x) (fst v x)) ∙ D.pointed X v
