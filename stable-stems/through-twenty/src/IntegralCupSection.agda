{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IntegralCupSection where

-- Integral representatives of binary classes, with the representative
-- retained as a pointed map. The degree parameter is shifted by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ; _+ₕ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-assoc; mul-zero-left)
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
import IntegralModTwoSum as Plus
import ReductionCupTwo as Cup
import SphereReductionDomain

module On (X : Pointed₀) where
  module A = Cartan.Construction (typ X)
  open A public using (H; cupH⁺; SqH⁺)
  module Z (n : ℕ) = SphereReductionDomain.At (suc n)

  Red : (n : ℕ) → (X →∙ Z.Z n) → H (2 + n)
  Red n f = ∣ fst (Z.s n ∘∙ f) ∣₂

  Represents : (n : ℕ) → H (2 + n) → Type
  Represents n u = Σ[ f ∈ (X →∙ Z.Z n) ] Red n f ≡ u

  change : {n : ℕ} {u v : H (2 + n)} → u ≡ v → Represents n u → Represents n v
  change p (f , e) = f , (e ∙ p)

  abstract
    zero-class : (n : ℕ) → Represents n (0ₕ (2 + n))
    zero-class n = const∙ _ _ , cong ∣_∣₂ (funExt λ _ → snd (Z.s n))

    sum : (n : ℕ) {u v : H (2 + n)} → Represents n u → Represents n v → Represents n (u +ₕ v)
    sum n (f , p) (g , q) = Plus.At.sum (suc n) f g ,
      (cong (ST.map fst) (Plus.At.reads (suc n) f g) ∙ cong₂ _+ₕ_ p q)

    times : (f : X →∙ Z.Z 0) (n : ℕ) {u : H (2 + n)} →
      Represents n u → Represents (2 + n) (cupH⁺ 2 (2 + n) (Red 0 f) u)
    times f n (g , p) = ((λ x → fst f x ⌣ₖ fst g x) ,
      (cong (fst f (pt X) ⌣ₖ_) (snd g) ∙ ⌣ₖ-0ₖ 2 (2 + n) _)) ,
      (cong ∣_∣₂ (funExt λ x → Cup.At.reads n (fst f x) (fst g x))
        ∙ cong (cupH⁺ 2 (2 + n) (Red 0 f)) p)

    zero-class-left : (n m : ℕ) (u : H m) → cupH⁺ n m (0ₕ n) u ≡ 0ₕ (n + m)
    zero-class-left n m = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (funExt λ x → mul-zero-left n m (g x))

    combine : (m : ℕ) (u : H 2) (v : H m) (n : ℕ) (w : H n) →
      cupH⁺ 2 (m + n) u (cupH⁺ m n v w) ≡ cupH⁺ (2 + m) n (cupH⁺ 2 m u v) w
    combine m = ST.elim2 (λ _ _ → isSetΠ λ _ → isSetΠ λ _ → ST.isSetPathImplicit) λ u v n →
      ST.elim (λ _ → ST.isSetPathImplicit) λ w →
        cong ∣_∣₂ (funExt λ x → subst (λ (q : 2 + (m + n) ≡ 2 + (m + n)) → PathP (λ i →
          Cubical.Homotopy.EilenbergMacLane.Base.EM ℤ/2 (q i))
          (mul 2 (m + n) (u x) (mul m n (v x) (w x)))
          (mul (2 + m) n (mul 2 m (u x) (v x)) (w x)))
          (isSetℕ _ _ (Cubical.Data.Nat.+-assoc 2 m n) refl)
          (mul-assoc 2 m n (u x) (v x) (w x)))
