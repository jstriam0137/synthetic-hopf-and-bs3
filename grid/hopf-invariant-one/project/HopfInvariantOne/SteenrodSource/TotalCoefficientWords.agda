{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.TotalCoefficientWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Cohomology.EilenbergMacLane.Base
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.SteenrodSource.CoefficientWords
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.PowerAdditivity using (coefficient-square)
open import HopfInvariantOne.SteenrodSource.WordIdentityDescent using (sumBelowₖ)
open import HopfInvariantOne.SteenrodSource.QuadraticBinomial using (scaleₖ)
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.Algebra.PrimaryAdem as Primary

open PlusBis

module Construction {ℓ} (A : Type ℓ) where
  module T = Total.Construction A
  module P = Primary.Additive T.total
  open AbGroupStr (T.total .snd) renaming (_+_ to _+G_)

  rep : (n : ℕ) → (A → EM ℤ/2 n) → T.total .fst
  rep n f = T.ι n ST.∣ f ∣₂

  rep-zero : (n : ℕ) → rep n (λ _ → 0ₖ n) ≡ 0g
  rep-zero n = T.ι-zero n

  rep-add : (n : ℕ) (f g : A → EM ℤ/2 n)
    → rep n (λ x → f x +ₖ g x) ≡ rep n f +G rep n g
  rep-add n f g = IsGroupHom.pres· (T.ι-hom n .snd) ST.∣ f ∣₂ ST.∣ g ∣₂

  rep-scale : (n : ℕ) (b : Bool) (f : A → EM ℤ/2 n)
    → rep n (λ x → scaleₖ n b (f x)) ≡ P.scale b (rep n f)
  rep-scale n false f = rep-zero n
  rep-scale n true f = refl

  rep-C-output : (n : ℕ) (f : A → EM ℤ/2 n) {k l : ℕ} → k ≡ l
    → rep k (λ x → C n (f x) k) ≡ rep l (λ x → C n (f x) l)
  rep-C-output n f p i = rep (p i) (λ x → C n (f x) (p i))

  rep-W-output : (N b : ℕ) (f : A → EM ℤ/2 N) {k l : ℕ} → k ≡ l
    → rep k (λ x → W N k b (f x)) ≡ rep l (λ x → W N l b (f x))
  rep-W-output N b f p i = rep (p i) (λ x → W N (p i) b (f x))

  abstract
    Sq-rep-below : (n i : ℕ) (below : i ≤ n) (f : A → EM ℤ/2 n)
      → T.Sq i .fst (rep n f) ≡ rep (n + i) (λ x → C n (f x) (n + i))
    Sq-rep-below n i below f = T.Sq-below n i below ST.∣ f ∣₂
      ∙ cong (rep (i +' n)) (funExt λ x → sym (coefficient-square n i below (f x)))
      ∙ rep-C-output n f {k = i +' n} {l = n + i} (+'≡+ i n ∙ +-comm i n)

    Sq-rep-above : (n i : ℕ) (above : n < i) (f : A → EM ℤ/2 n)
      → T.Sq i .fst (rep n f) ≡ rep (n + i) (λ x → C n (f x) (n + i))
    Sq-rep-above n i above f = T.Sq-above n i (<-asym above) ST.∣ f ∣₂
      ∙ sym (cong (rep (n + i)) (funExt λ x →
          coefficient-above (double n) (coefficients n (f x)) (n + i)
            (subst (_< n + i) (sym (+'≡+ n n)) (<-+ˡ {m = n} {n = i} {k = n} above)))
        ∙ rep-zero (n + i))

    Sq-rep : (n i : ℕ) (f : A → EM ℤ/2 n)
      → T.Sq i .fst (rep n f) ≡ rep (n + i) (λ x → C n (f x) (n + i))
    Sq-rep n i f = Sum.rec (λ p → Sq-rep-below n i p f)
      (λ p → Sq-rep-above n i p f) (Dichotomyℕ i n)

    Sq-word : (N a b : ℕ) (f : A → EM ℤ/2 N)
      → T.Sq a .fst (T.Sq b .fst (rep N f))
        ≡ rep (N + (a + b)) (λ x → W N (N + (a + b)) b (f x))
    Sq-word N a b f = cong (T.Sq a .fst) (Sq-rep N b f)
      ∙ Sq-rep (N + b) a (λ x → C N (f x) (N + b))
      ∙ rep-C-output (N + b) (λ x → C N (f x) (N + b))
          {k = (N + b) + a} {l = N + (a + b)}
          (sym (+-assoc N b a) ∙ cong (N +_) (+-comm b a))

    Sq-complementary-word : (N total j : ℕ) → j ≤ total → (f : A → EM ℤ/2 N)
      → T.Sq (total ∸ j) .fst (T.Sq j .fst (rep N f))
        ≡ rep (N + total) (λ x → W N (N + total) j (f x))
    Sq-complementary-word N total j bound f = Sq-word N (total ∸ j) j f
      ∙ rep-W-output N j f {k = N + ((total ∸ j) + j)} {l = N + total}
          (cong (N +_) (≤-∸-+-cancel {m = j} {n = total} bound))

    rep-weighted-sum : (n count : ℕ) (weights : ℕ → Bool) (f : ℕ → A → EM ℤ/2 n)
      → rep n (λ x → sumBelowₖ n count (λ j → scaleₖ n (weights j) (f j x)))
        ≡ P.sumBelow count (λ j → P.scale (weights j) (rep n (f j)))
    rep-weighted-sum n zero weights f = rep-zero n
    rep-weighted-sum n (suc count) weights f =
      rep-add n (λ x → scaleₖ n (weights count) (f count x))
        (λ x → sumBelowₖ n count (λ j → scaleₖ n (weights j) (f j x)))
      ∙ cong₂ _+G_ (rep-scale n (weights count) (f count)) (rep-weighted-sum n count weights f)
