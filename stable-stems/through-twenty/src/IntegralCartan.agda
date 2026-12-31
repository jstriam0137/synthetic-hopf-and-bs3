{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IntegralCartan where

-- If all squares of u have specified integral representatives, so
-- do all squares of c u for an integral class c of degree two.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module EvenCupSection where
  -- Integral representatives of binary classes, with the representative
  -- retained as a pointed map. The degree parameter is shifted by two.
  import Cubical.Homotopy.EilenbergMacLane.Base
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Sigma using (Σ-syntax)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ; _+ₕ_)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
  open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺-zero; Sq⁺-additive)
  open import PointwiseEven using (Even; integral; product)
  open import Cubical.Data.Sigma using (_×_)
  import IntegralCupSection
  import IntegralModTwoSum as Plus
  import ReductionCupTwo as Cup

  module On (X : Pointed₀) where
    open IntegralCupSection.On X public using (module A; H; cupH⁺; SqH⁺; module Z; Red; combine; zero-class-left)

    Regular : (n : ℕ) → (X →∙ Z.Z n) → Type
    Regular n f = (x : typ X) → Even (2 + n) (fst (Z.s n) (fst f x))

    Represents : (n : ℕ) → H (2 + n) → Type
    Represents n u = Σ[ f ∈ (X →∙ Z.Z n) ] (Red n f ≡ u) × Regular n f

    change : {n : ℕ} {u v : H (2 + n)} → u ≡ v → Represents n u → Represents n v
    change p (f , e , a) = f , (e ∙ p) , a

    abstract
      zero-class : (n : ℕ) → Represents n (0ₕ (2 + n))
      zero-class n = const∙ _ _ , cong ∣_∣₂ (funExt λ _ → snd (Z.s n)) ,
        λ x → subst (Even (2 + n)) (sym (snd (Z.s n))) (λ i _ → Sq⁺-zero _ i)

      sum : (n : ℕ) {u v : H (2 + n)} → Represents n u → Represents n v → Represents n (u +ₕ v)
      sum n (f , p , a) (g , q , b) = Plus.At.sum (suc n) f g ,
        (cong (ST.map fst) (Plus.At.reads (suc n) f g) ∙ cong₂ _+ₕ_ p q) ,
        λ x → subst (Even (2 + n)) (sym (Plus.At.reduction-add (suc n) (fst f x) (fst g x)))
          (λ i h → Sq⁺-additive _ i _ _ ∙ cong₂ _+ₖ_ (a x i h) (b x i h) ∙ rUnitₖ _ _)

      times : (f : X →∙ Z.Z 0) (n : ℕ) {u : H (2 + n)} →
        Represents n u → Represents (2 + n) (cupH⁺ 2 (2 + n) (Red 0 f) u)
      times f n (g , p , a) = ((λ x → fst f x ⌣ₖ fst g x) ,
        (cong (fst f (pt X) ⌣ₖ_) (snd g) ∙ ⌣ₖ-0ₖ 2 (2 + n) _)) ,
        (cong ∣_∣₂ (funExt λ x → Cup.At.reads n (fst f x) (fst g x))
          ∙ cong (cupH⁺ 2 (2 + n) (Red 0 f)) p) ,
        λ x → subst (Even (4 + n)) (sym (Cup.At.reads n (fst f x) (fst g x)))
          (product 2 (2 + n) _ _ (integral (fst f x)) (a x))

open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; injSuc; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; pred-≤-pred; ≤-trans; ≤-sucℕ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ)
open import HopfInvariantOne.SteenrodSource.CartanSquares using (cartan-summand-degree)

import PointwiseEven

module On (X : Pointed₀) where
  open EvenCupSection.On X public

  Squares : (n : ℕ) → H (2 + n) → Type
  Squares n u = (i : ℕ) → Represents (n + i) (SqH⁺ (2 + n) i u)

  private
    along : {n m : ℕ} (p : 2 + n ≡ 2 + m) {u : H (2 + n)} →
      Represents n u → Represents m (subst H p u)
    along {n} {m} p {u} a = subst (λ q → Represents m (subst H q u))
      (isSetℕ _ _ (cong (2 +_) b) p)
      (J (λ r q → Represents r (subst H (cong (2 +_) q) u))
        (change (sym (transportRefl u)) a) b)
      where b = injSuc (injSuc p)

  module By (f : X →∙ Z.Z 0) (first : SqH⁺ 2 1 (Red 0 f) ≡ 0ₕ 3) where
    u = Red 0 f

    private
      one : SqH⁺ 2 0 u ≡ u
      one = sym (transportRefl _) ∙ A.SqH⁺-identity 2 u

      high : (k : ℕ) → SqH⁺ 2 (3 + k) u ≡ 0ₕ (5 + k)
      high k = A.SqH⁺-above 2 (3 + k) (k , Cubical.Data.Nat.+-comm k 3) u

      factor : (i n : ℕ) (v : H (2 + n)) → Represents n v →
        Represents (i + (2 + n)) (cupH⁺ (2 + i) (2 + n) (SqH⁺ 2 i u) v)
      factor zero n v r = change (cong (λ t → cupH⁺ 2 (2 + n) t v) (sym one)) (times f n r)
      factor 1 n v r = change (sym (cong (λ t → cupH⁺ 3 (2 + n) t v) first
        ∙ zero-class-left 3 (2 + n) v)) (zero-class _)
      factor 2 n v r = change (combine 2 u u (2 + n) v
        ∙ cong (λ z → cupH⁺ 4 (2 + n) z v) (sym (A.SqH⁺-top 2 u)))
        (times f (2 + n) (times f n r))
      factor (suc (suc (suc k))) n v r = change
        (sym (cong (λ t → cupH⁺ (5 + k) (2 + n) t v) (high k)
          ∙ zero-class-left (5 + k) (2 + n) v)) (zero-class _)

    abstract
      single : Squares 0 u
      single zero = f , sym one , (λ x → PointwiseEven.integral (fst f x))
      single 1 = change (sym first) (zero-class 1)
      single 2 = change (sym (A.SqH⁺-top 2 u)) (times f 0 (f , refl , (λ x → PointwiseEven.integral (fst f x))))
      single (suc (suc (suc i))) = change (sym (high i)) (zero-class _)

      step : (n : ℕ) (v : H (2 + n)) → Squares n v → Squares (2 + n) (cupH⁺ 2 (2 + n) u v)
      step n v r i = change (sym (A.SqH⁺-Cartan 2 (2 + n) i u v)) (total (suc i) ≤-refl)
        where
        term : ℕ → H (4 + (n + i))
        term = A.cartan-class-term 2 (2 + n) i u v
        part : (j : ℕ) → j ≤ i → Represents (2 + (n + i)) (term j)
        part j p = change (sym (A.cartan-class-term-below 2 (2 + n) i u v j p))
          (along (cartan-summand-degree 2 (2 + n) i j p)
            (factor (i ∸ j) (n + j) (SqH⁺ (2 + n) j v) (r j)))

        total : (k : ℕ) → k ≤ suc i → Represents (2 + (n + i)) (A.sumH (4 + (n + i)) k term)
        total zero p = zero-class _
        total (suc k) p = sum (2 + (n + i)) (part k (pred-≤-pred p)) (total k (≤-trans ≤-sucℕ p))
