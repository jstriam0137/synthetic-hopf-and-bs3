{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AdmissiblePolynomialWindow where

-- In the polynomial model indexed by the strict words, the homogeneous
-- monomials of degree n+d, with d<n, are exactly single generators. The
-- monomials are the actual pinned FreeComMonoid, including its symmetries.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List using (discreteList)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
import Cubical.HITs.FreeComMonoids.Base as FCM
open import HopfInvariantOne.Algebra.AdmissibleWords
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.PolynomialCoefficients as Poly

-- Generic low-degree argument for a polynomial monoid whose generators
-- all have positive degree at least n (no basis hypothesis about a space).
module Low (V : Type) (disc : Discrete V) (weight : V → ℕ)
  (n : ℕ) (pos : 0 < n) (minimum : ∀ v → n ≤ weight v) where
  M = FCM.FreeComMonoid V
  deg : M → ℕ
  deg = Poly.Degree.value V weight

  mark : V → V → ℕ
  mark v u with disc v u
  ... | yes _ = 1
  ... | no _ = 0

  mark-same : ∀ v → mark v v ≡ 1
  mark-same v with disc v v
  ... | yes p = refl
  ... | no p = Empty.rec (p refl)

  mark-different : ∀ v u → (v ≡ u → ⊥) → mark v u ≡ 0
  mark-different v u ne with disc v u
  ... | yes p = Empty.rec (ne p)
  ... | no p = refl

  generator-injective : ∀ v u → FCM.⟦ v ⟧ ≡ FCM.⟦ u ⟧ → v ≡ u
  generator-injective v u p with disc v u
  ... | yes same = same
  ... | no ne = Empty.rec (snotz (sym (mark-same v)
    ∙ cong (Poly.Degree.value V (mark v)) p ∙ mark-different v u ne))

  Single : M → Type
  Single x = Σ[ v ∈ V ] FCM.⟦ v ⟧ ≡ x

  single-prop : ∀ x → isProp (Single x)
  single-prop x (v , p) (u , q) = Σ≡Prop (λ _ → FCM.trunc _ _)
    (generator-injective v u (p ∙ sym q))

  zero-degree-unit : ∀ x → deg x ≡ 0 → x ≡ FCM.ε
  zero-degree-unit = FCM.ElimProp.f {B = λ x → deg x ≡ 0 → x ≡ FCM.ε}
    (isPropΠ λ _ → FCM.trunc _ _) (λ v e → Empty.rec
      (¬-<-zero (subst (0 <_) e (<≤-trans pos (minimum v))))) (λ _ → refl)
    λ {x} {y} hx hy p →
      let both = m+n≡0→m≡0×n≡0 {deg x} {deg y} p
      in cong₂ FCM._·_ (hx (both .fst)) (hy (both .snd)) ∙ FCM.identityᵣ FCM.ε

  positive-lower : ∀ x → 0 < deg x → n ≤ deg x
  positive-lower = FCM.ElimProp.f {B = λ x → 0 < deg x → n ≤ deg x}
    (isPropΠ λ _ → isProp≤) (λ v _ → minimum v) (λ p → Empty.rec (¬-<-zero p)) (λ {x} {y} → product {x} {y})
    where
    product : ∀ {x y : M} → (0 < deg x → n ≤ deg x)
      → (0 < deg y → n ≤ deg y) → 0 < deg x + deg y → n ≤ deg x + deg y
    product {x} {y} hx hy p with splitℕ-< 0 (deg x)
    ... | inl xp = ≤-trans (hx xp) ≤SumLeft
    ... | inr xz = ≤-trans (hy (subst (0 <_) (cong (_+ deg y) (≤0→≡0 xz)) p)) ≤SumRight

  no-product-in-window : ∀ x y → 0 < deg x → 0 < deg y → n + n ≤ deg (x FCM.· y)
  no-product-in-window x y p q = ≤-+-≤ (positive-lower x p) (positive-lower y q)

  identify-single : ∀ x → 0 < deg x → deg x < n + n → Single x
  identify-single = FCM.ElimProp.f {B = λ x → 0 < deg x → deg x < n + n → Single x}
    (isPropΠ2 λ _ _ → single-prop _) (λ v _ _ → v , refl) (λ p _ → Empty.rec (¬-<-zero p)) product
    where
    product : ∀ {x y : M} → (0 < deg x → deg x < n + n → Single x)
      → (0 < deg y → deg y < n + n → Single y)
      → 0 < deg x + deg y → deg x + deg y < n + n → Single (x FCM.· y)
    product {x} {y} hx hy pos-xy low with splitℕ-< 0 (deg x) | splitℕ-< 0 (deg y)
    ... | inl px | inl py = Empty.rec (<-asym low (no-product-in-window x y px py))
    ... | inl px | inr zy =
      let s = hx px (≤<-trans ≤SumLeft low)
      in s .fst , s .snd ∙ sym (FCM.identityᵣ x)
        ∙ cong (x FCM.·_) (sym (zero-degree-unit y (≤0→≡0 zy)))
    ... | inr zx | py =
      let dz = ≤0→≡0 zx
          sy = hy (subst (0 <_) (cong (_+ deg y) dz) pos-xy) (≤<-trans ≤SumRight low)
      in sy .fst , sy .snd ∙ sym (FCM.identityₗ y)
        ∙ cong (FCM._· y) (sym (zero-degree-unit x dz))

discrete-strict : ∀ n → Discrete (Strict n)
discrete-strict n v u with discreteList discreteℕ (v .fst) (u .fst)
... | yes same = yes (strict-ext same)
... | no ne = no (λ p → ne (cong fst p))

module Window (n d : ℕ) (positive : 0 < n) (small : d < n) where
  variable-degree : Strict n → ℕ
  variable-degree v = n + degree (v .fst)

  module P = Low (Strict n) (discrete-strict n) variable-degree n positive (λ _ → ≤SumLeft)
  Monomial = P.M
  Monomials = Σ[ x ∈ Monomial ] P.deg x ≡ n + d

  variable-word : (t : BasisWord d) → Strict n
  variable-word (w , h , e) = w , h , ≤<-trans (excess≤degree w) (subst (_< n) (sym e) small)

  to-monomial : BasisWord d → Monomials
  to-monomial t = FCM.⟦ variable-word t ⟧ , cong (n +_) (t .snd .snd)

  singleton-witness : (x : Monomials) → P.Single (x .fst)
  singleton-witness (m , e) = P.identify-single m
    (subst (0 <_) (sym e) (<≤-trans positive ≤SumLeft))
    (subst (_< n + n) (sym e) (<-+ˡ {k = n} small))

  from-monomial : Monomials → BasisWord d
  from-monomial x =
    let v = singleton-witness x .fst
        singleton-equality = singleton-witness x .snd
    in v .fst , v .snd .fst , inj-m+ {m = n} (cong P.deg singleton-equality ∙ x .snd)

  window-iso : Iso (BasisWord d) Monomials
  Iso.fun window-iso = to-monomial
  Iso.inv window-iso = from-monomial
  Iso.sec window-iso x = Σ≡Prop (λ _ → isSetℕ _ _)
    (cong FCM.⟦_⟧ (strict-ext refl) ∙ singleton-witness x .snd)
  Iso.ret window-iso t = Σ≡Prop (λ w → isProp× (admissible-prop w) (isSetℕ _ _))
    (cong fst (P.generator-injective _ _ (singleton-witness (to-monomial t) .snd)))

  window-equivalence : BasisWord d ≃ Monomials
  window-equivalence = isoToEquiv window-iso
