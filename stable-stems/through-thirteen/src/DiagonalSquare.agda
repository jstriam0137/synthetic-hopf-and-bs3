{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DiagonalSquare where

-- The universal diagonal of the two-point power on S¹⁰.
-- Cartan reduces the calculation to the parity of the binomial
-- coefficient (10 choose 2). Cancellation is in the parameter t.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (1ₖ-⌣ₖ)
import HopfInvariantOne.Geometry.InitialCoordinateParity as Init
open import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives using (rep; represents)
open import HopfInvariantOne.Algebra.SteenrodMilnorProjectivePowers using (square-on-power)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf using (+'-suc₁)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2 using (⌣ₖ₂)
open import HopfInvariantOne.SteenrodSource.CartanSquares
open import HopfInvariantOne.SteenrodSource.SqExtended
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import SphericalPower
open PlusBis

subst-injective : (A : ℕ → Type₀) {n m : ℕ} (p : n ≡ m) (x y : A n) →
  subst A p x ≡ subst A p y → x ≡ y
subst-injective A p x y h = sym (subst⁻Subst A p x) ∙ cong (subst⁻ A p) h ∙ subst⁻Subst A p y

abstract
  step : (d : ℕ) (t : K 1) → mul 1 d t (rep d t) ≡ rep (suc d) t
  step d t = mul-source 1 d t (rep d t)
      ∙ cong (λ p → subst K p (⌣ₖ₂ {n = 1} {m = d} t (rep d t)))
        (isSetℕ _ _ (+'≡+ 1 d) (+'-suc₁ d))

  assoc : (d n : ℕ) (t : K 1) (y : K d) (x : K n) →
    mul 1 (d + n) t (mul d n y x) ≡ mul (suc d) n (mul 1 d t y) x
  assoc d n t y x = sym (degree-loop _ (+-assoc 1 d n) (mul 1 (d + n) t (mul d n y x)))
    ∙ fromPathP (mul-assoc 1 d n t y x)

  as-product : (d n : ℕ) (x : K n) (t : K 1) → iterate d n x t ≡ mul d n (rep d t) x
  as-product zero n x t = sym (mul-source 0 n (rep 0 t) x
    ∙ degree-loop n (+'≡+ 0 n) (⌣ₖ₂ {n = 0} {m = n} (rep 0 t) x) ∙ 1ₖ-⌣ₖ {G'' = ℤ/2Ring} n x)
  as-product (suc d) n x t = cong (mul 1 (d + n) t) (as-product d n x t)
    ∙ assoc d n t (rep d t) x
    ∙ cong (λ z → mul (suc d) n z x) (step d t)
  cancel : (d n : ℕ) (x : K n) → ((t : K 1) → iterate d n x t ≡ o _) → x ≡ o n
  cancel zero n x h = h (o 1)
  cancel (suc d) n x h = cancel d n x
    (funExt⁻ (universal-cup-cancel (d + n) (iterate d n x) (λ _ → o (d + n)) λ t →
      subst-injective K (+'≡+ 1 (d + n))
        (⌣ₖ₂ {n = 1} {m = d + n} t (iterate d n x t)) (⌣ₖ₂ {n = 1} {m = d + n} t (o _))
        (sym (mul-source 1 (d + n) t (iterate d n x t)) ∙ h t
          ∙ sym (mul-zero-right 1 (d + n) t)
          ∙ mul-source 1 (d + n) t (o _))))

  projective : T.∥ ((t : K 1) → Sq⁺ 10 2 (rep 10 t) ≡ rep 12 t) ∥₁
  projective = T.map funExt⁻ (Iso.fun (ST.PathIdTrunc₀Iso
    {a = λ t → Sq⁺ 10 2 (rep 10 t)} {b = rep 12})
      (cong (ST.map (λ f t → Sq⁺ 10 2 (f t))) (represents 10)
        ∙ square-on-power 10 2 ∙ sym (represents 12)))

  cartan : (x y : K 10) → Sq⁺ 10 1 y ≡ o 11 → Sq⁺ 10 2 y ≡ o 12 →
    Path (K 22) (Sq⁺ 20 2 (mul 10 10 x y)) (mul 12 10 (Sq⁺ 10 2 x) y)
  cartan x y p q = Sq⁺-Cartan 10 10 2 x y
    ∙ cong₂ add last (cong₂ add middle (cong₂ add first refl))
    ∙ lUnitₖ 22 _ ∙ lUnitₖ 22 _ ∙ rUnitₖ 22 _
    where
    add : K 22 → K 22 → K 22
    add = _+ₖ_ {G = ℤ/2} {n = 22}
    term : ℕ → K 22
    term = cartan-term 10 10 2 x y
    last : term 2 ≡ o 22
    last = cartan-term-below 10 10 2 x y 2 (0 , refl)
      ∙ degree-loop 22 (cartan-summand-degree 10 10 2 2 (0 , refl)) _
      ∙ cong (mul 10 12 (Sq⁺ 10 0 x)) q ∙ mul-zero-right 10 12 _
    middle : term 1 ≡ o 22
    middle = cartan-term-below 10 10 2 x y 1 (1 , refl)
      ∙ degree-loop 22 (cartan-summand-degree 10 10 2 1 (1 , refl)) _
      ∙ cong (mul 11 11 (Sq⁺ 10 1 x)) p ∙ mul-zero-right 11 11 _
    first : Path (K 22) (term 0) (mul 12 10 (Sq⁺ 10 2 x) y)
    first = cartan-term-below 10 10 2 x y 0 (2 , refl)
      ∙ degree-loop 22 (cartan-summand-degree 10 10 2 0 (2 , refl)) _
      ∙ cong (mul 12 10 (Sq⁺ 10 2 x)) (C-identity 10 y)

  compute : (z : K 20) (y x : K 10) (a : K 12) (c : K 22) →
    z ≡ mul 10 10 x y → Sq⁺ 10 1 y ≡ o 11 → Sq⁺ 10 2 y ≡ o 12 →
    Sq⁺ 10 2 x ≡ a → c ≡ mul 12 10 a y → Sq⁺ 20 2 z ≡ c
  compute z y x a c h p q e r =
    cong (Sq⁺ 20 2) h ∙ cartan x y p q ∙ cong (λ u → mul 12 10 u y) e ∙ sym r

  paired : (b : S₊ 10 → K 10) →
    ((s : S₊ 10) (t : K 1) → power 10 (b s) t ≡ iterate 10 10 (b s) t) →
    ((t : K 1) → Sq⁺ 10 2 (rep 10 t) ≡ rep 12 t) →
    ((s : S₊ 10) → Sq⁺ 10 1 (b s) ≡ o 11) →
    ((s : S₊ 10) → Sq⁺ 10 2 (b s) ≡ o 12) →
    (s : S₊ 10) (t : K 1) → Path (K 22) (Sq⁺ 20 2 (power 10 (b s) t)) (iterate 12 10 (b s) t)
  paired b f g p q s t = compute (power 10 (b s) t) (b s) (rep 10 t) (rep 12 t)
    (iterate 12 10 (b s) t) (f s t ∙ as-product 10 10 (b s) t)
    (p s) (q s) (g t) (as-product 12 10 (b s) t)

  formula : (b : S₊ 10 → K 10) → T.∥ ((s : S₊ 10) (t : K 1) →
    Path (K 22) (Sq⁺ 20 2 (power 10 (b s) t)) (iterate 12 10 (b s) t)) ∥₁
  formula b = T.map2 (λ h k → h (fst k) (snd k))
    (T.map2 (paired b) (spherical b) projective)
    (T.map2 _,_ (high 0 10 (λ s → Sq⁺ 10 1 (b s))) (high 1 10 (λ s → Sq⁺ 10 2 (b s))))

  recover : (b : S₊ 10 → K 10) →
    ((s : S₊ 10) (t : K 1) → Path (K 22) (Sq⁺ 20 2 (power 10 (b s) t)) (o 22)) →
    T.∥ (b ≡ (λ _ → o 10)) ∥₁
  recover b h = T.map (λ f → funExt λ s → cancel 12 10 (b s) (λ t → sym (f s t) ∙ h s t)) (formula b)

module A = Init.Sphere 8
b : S₊ 10 → K 10
b = A.I.fundamental .fst

abstract
  detects : ((s : S₊ 10) (t : K 1) → Path (K 22) (Sq⁺ 20 2 (power 10 (b s) t)) (o 22)) → ⊥
  detects h = T.rec isProp⊥ (λ p → A.fundamental-nonzero
    (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 10) p))) (recover b h)
