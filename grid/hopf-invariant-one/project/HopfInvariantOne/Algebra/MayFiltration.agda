{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayFiltration where

-- Genuine increasing, multiplicative May filtration subgroups of the
-- original countable tensor polynomial algebra. The support selector
-- is transported along a proved polynomial/monomial-basis equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec; ≤-refl; ≤-trans; ≤-+-≤; ≤SumLeft; ≤SumRight)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Bool.Base using (Bool; true; false; not; _and_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Relation.Nullary
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.FreeComMonoids.Base as FCM
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Algebra.CommRing.Polynomials.Typevariate.UniversalProperty as U
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.PolynomialSelection as Selection

module Construction (arity : ℕ) where
  module W = Weight.Construction arity
  open W using (Variable; weight; cost)
  open W.M using (Monomial; power)
  module S = Selection.Construction Variable
  module P = S.Presentation
  Ring = CP.PolynomialRing Variable
  module R = CommRingStr (Ring .snd)

  within : ℕ → Monomial → Bool
  within p m with ≤Dec (weight m) p
  ... | yes _ = true
  ... | no _ = false

  within-sound : (p : ℕ) (m : Monomial) → within p m ≡ true → weight m ≤ p
  within-sound p m selected with ≤Dec (weight m) p
  ... | yes bound = bound
  ... | no _ = Empty.rec (false≢true selected)

  within-complete : (p : ℕ) (m : Monomial) → weight m ≤ p → within p m ≡ true
  within-complete p m bound with ≤Dec (weight m) p
  ... | yes _ = refl
  ... | no excluded = Empty.rec (excluded bound)

  module Level (p : ℕ) = S.Subset (within p)

  Filtered : ℕ → AbGroup ℓ-zero
  Filtered p = Level.Group p

  select : (p : ℕ) → AbGroupHom (CommRing→AbGroup Ring) (CommRing→AbGroup Ring)
  select p = S.select (within p)

  inclusion : (p : ℕ) → AbGroupHom (Filtered p) (CommRing→AbGroup Ring)
  inclusion p = Level.inclusion p

  project : (p : ℕ) → AbGroupHom (CommRing→AbGroup Ring) (Filtered p)
  project p = Level.project p

  monomial : (p : ℕ) (m : Monomial) → weight m ≤ p → Filtered p .fst
  monomial p m bound = P.monomial-value m ,
    S.select-excluded (λ n → not (within p n)) m (cong not (within-complete p m bound))

  unit : Filtered 0 .fst
  unit = monomial 0 FCM.ε ≤-refl

  binary-generator : (v : Variable) (k : ℕ) → Filtered (cost v) .fst
  binary-generator v k = monomial (cost v) (power FCM.⟦ v ⟧ (CF.twoPower k))
    (subst (_≤ cost v) (sym (W.weight-binary-generator v k)) ≤-refl)

  product-contained : (p q : ℕ) (m n : Monomial)
    → within p m ≡ true → within q n ≡ true → within (p + q) (m FCM.· n) ≡ true
  product-contained p q m n inP inQ = within-complete (p + q) (m FCM.· n)
    (≤-trans (W.weight-product m n) (≤-+-≤ (within-sound p m inP) (within-sound q n inQ)))

  module Product (p q : ℕ) = S.Multiplication
    (within p) (within q) (within (p + q)) (product-contained p q)

  product : (p q : ℕ) → Filtered p .fst → Filtered q .fst → Filtered (p + q) .fst
  product p q = Product.product p q

  leftLinear : (p q : ℕ) (b : Filtered q .fst) → AbGroupHom (Filtered p) (Filtered (p + q))
  leftLinear p q = Product.leftLinear p q

  rightLinear : (p q : ℕ) (a : Filtered p .fst) → AbGroupHom (Filtered q) (Filtered (p + q))
  rightLinear p q = Product.rightLinear p q

  product-is-polynomial-product : (p q : ℕ) (a : Filtered p .fst) (b : Filtered q .fst)
    → product p q a b .fst ≡ a .fst R.· b .fst
  product-is-polynomial-product p q a b = refl

  private
    disjoint-booleans : (b c : Bool) → (b ≡ true → c ≡ true) → not c and b ≡ false
    disjoint-booleans false false implication = refl
    disjoint-booleans false true implication = refl
    disjoint-booleans true false implication = Empty.rec (false≢true (implication refl))
    disjoint-booleans true true implication = refl

  enlarge-after-select : (p q : ℕ) → p ≤ q → (a : Ring .fst)
    → Level.discard q .fst (select p .fst a) ≡ R.0r
  enlarge-after-select p q le a = cong P.decode
    (cong (S.S.select (λ m → not (within q m)) .fst)
      (P.encode-decode (S.S.select (within p) .fst (P.encode .fst a)))
    ∙ S.S.select-compose (λ m → not (within q m)) (within p) (P.encode .fst a)
    ∙ S.S.select-cong (λ m → not (within q m) and within p m) (λ _ → false)
        (λ m → disjoint-booleans (within p m) (within q m)
          (λ selected → within-complete q m (≤-trans (within-sound p m selected) le)))
        (P.encode .fst a)
    ∙ S.S.select-none (P.encode .fst a))

  enlarge : (p q : ℕ) → p ≤ q → AbGroupHom (Filtered p) (Filtered q)
  enlarge p q le .fst a = a .fst ,
    (cong (Level.discard q .fst) (sym (Level.fixed p a)) ∙ enlarge-after-select p q le (a .fst))
  enlarge p q le .snd = makeIsGroupHom λ a b → kerGroup≡ (Level.discard q) refl

  enlarge-is-inclusion : (p q : ℕ) (le : p ≤ q) (a : Filtered p .fst)
    → enlarge p q le .fst a .fst ≡ a .fst
  enlarge-is-inclusion p q le a = refl

  Bounded : Ring .fst → Type₀
  Bounded a = PT.∥ Σ[ p ∈ ℕ ] Σ[ x ∈ Filtered p .fst ] (x .fst ≡ a) ∥₁

  private
    variable-bounded : {v : Variable} → Bounded (CP.Polynomial.var v)
    variable-bounded {v} = PT.∣ cost v ,
      monomial (cost v) FCM.⟦ v ⟧ (subst (_≤ cost v) (sym (W.weight-generator v)) ≤-refl) , refl ∣₁

    constant-bounded : {b : Bool} → Bounded (CP.Polynomial.const b)
    constant-bounded {false} = PT.∣ 0 , AbGroupStr.0g (Filtered 0 .snd) , refl ∣₁
    constant-bounded {true} = PT.∣ 0 , unit , refl ∣₁

    sum-bounded : {a b : Ring .fst} → Bounded a → Bounded b → Bounded (a R.+ b)
    sum-bounded = PT.rec2 PT.squash₁ λ { (p , x , px) (q , y , py) →
      PT.∣ p + q ,
        AbGroupStr._+_ (Filtered (p + q) .snd)
          (enlarge p (p + q) ≤SumLeft .fst x) (enlarge q (p + q) ≤SumRight .fst y) ,
        cong₂ R._+_ px py ∣₁ }

    product-bounded : {a b : Ring .fst} → Bounded a → Bounded b → Bounded (a R.· b)
    product-bounded = PT.rec2 PT.squash₁ λ { (p , x , px) (q , y , py) →
      PT.∣ p + q , product p q x y , cong₂ R._·_ px py ∣₁ }

  exhaustive : (a : Ring .fst) → Bounded a
  exhaustive = U.elimProp (λ {x} → PT.squash₁)
    variable-bounded constant-bounded sum-bounded product-bounded
