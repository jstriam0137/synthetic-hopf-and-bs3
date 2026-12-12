{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CartanFormula where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Foundations.HLevels
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.GroupStructure using (-ₖ_)

private
  module CartanPair where
    -- Two reduced inputs. Collapsing the second S² cuts the
    -- truncation level by four. The other input is now in the range
    -- where vanishing on S² implies invariance under negation.
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.Path using (compPath→Square)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; ptSn)
    import Cubical.HITs.Pushout as P
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
    open import StemSeven.JamesDimension using (section-connectivity)
    open import StemSeven.EvenProjective using (X; o)
    open import StemSeven.CartanKernel using (s; conn; module On)

    private
      A : Pointed₀
      A = P.Pushout (λ _ → tt) s , P.inl tt
      high : isConnected 5 (typ A)
      high = isConnectedCofib 3 conn

    module Pair (T : Pointed₀) (c : isConnected 9 (typ (Ω T))) (l : isOfHLevel 10 (typ (Ω T)))
      (f : X → X → typ (Ω T)) (p : (a : S₊ 2) (y : X) → f (s a) y ≡ refl)
      (q : (x : X) (b : S₊ 2) → f x (s b) ≡ refl) where
      private
        M = A →∙ Ω T
        level : isOfHLevel 6 M
        level = isConnected→∙ {A = A} {B = Ω T} 5 5 high l
        g : X → typ A → typ (Ω T)
        g x (P.inl _) = refl
        g x (P.inr y) = f x y
        g x (P.push b i) = q x b (~ i)
        u : X → M
        u x = g x , refl
        Match : S₊ 2 → S₊ 2 → Type₀
        Match a b = q (s a) b ≡ p a (s b)
        agree : PT.∥ ((a b : S₊ 2) → Match a b) ∥₁
        agree = Dim.sphere 2 (λ a → (b : S₊ 2) → Match a b)
          (λ a → section-connectivity 2 (Dim.sphere 2) 3 (Match a)
            (λ b → isConnectedSubtr 5 2 (isConnectedPath 7 (isConnectedPath 8 c _ _) _ _)))
        trivial : ((a b : S₊ 2) → Match a b) → (a : S₊ 2) → u (s a) ≡ const∙ _ _
        trivial h a = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt k)
          where
          k : (z : typ A) → g (s a) z ≡ refl
          k (P.inl _) = refl
          k (P.inr y) = p a y
          k (P.push b i) = _▷_ {A = λ j → q (s a) b (~ j) ≡ refl}
            (λ j t → q (s a) b ((~ j) ∨ t)) (h a b) i
      abstract
        even : PT.∥ ((x y : X) → f x y ≡ f (-ₖ x) y) ∥₁
        even = PT.rec PT.squash₁ (λ h → PT.map (λ r x y → cong (λ v → fst v (P.inr y)) (r x))
          (On.even M level u (λ a → trivial h a ∙ sym (trivial h (Cubical.HITs.Sn.ptSn 2))))) agree

-- Cartan's formula on the product of two degree-two classes.
-- The normalisation of this first operation is twice the cube.
open import Cubical.Foundations.GroupoidLaws using (lCancel; lUnit; rCancel; rUnit; symDistr)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (-Distₗ)
open import StemSeven.ReducedPower using (ThreeLaw; eight; module With)
open import StemSeven.CartanKernel using (s)
open import StemSeven.EvenProjective using (X)
open import StemSeven.CartanTerms
open import StemSeven.CartanCoefficient
open import StemSeven.LineCartan using (reduce; twocube; module On)
open import StemSeven.CubeReduction using (Y)
open import StemSeven.CrossEffect using (module Four)
open import StemSeven.OddPlane using (trivial-at)
open CartanPair using (module Pair)

module Basic (T : Pointed₀) (u : isConnected 9 (typ (Ω T)))
  (r : isOfHLevel 10 (typ (Ω T))) (ep : (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl) where
  L = typ (Ω T)
  module A = Four T u r
  diff : L → L → L
  diff p q = sym p ∙ q

  abstract
    flip : (p q : L) → diff (sym p) (sym q) ≡ sym (diff p q)
    flip p q = A.commute p (sym q) ∙ sym (symDistr (sym p) q)

    cancel : (p q : L) → diff p q ≡ sym (diff p q) → p ≡ q
    cancel p q e = rUnit p ∙ cong (p ∙_) (sym (trivial-at T ep (diff p q) e))
      ∙ compPathl-cancel p q

module Work (T : Pointed₀) (cn : isConnected 9 (typ (Ω T)))
  (lvl : isOfHLevel 10 (typ (Ω T))) (ep : (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl)
  (φ : coHomK 4 → typ (Ω T)) (red : coHomK 8 → typ (Ω T))
  (neg : (x : coHomK 4) → φ (-ₖ x) ≡ sym (φ x))
  (neg' : (x : coHomK 8) → red (-ₖ x) ≡ sym (red x))
  (test : (a : S₊ 2) (v : X) → φ (s a ⌣ₖ v) ≡ red (s a ⌣ₖ twocube v)) where
  open Basic T cn lvl ep
  F G D : X → X → L
  F x y = φ (x ⌣ₖ y)
  G x y = red (terms x y)
  D x y = diff (F x y) (G x y)

  private
    abstract
      reflect : (x y : X) → D (-ₖ x) y ≡ sym (D x y)
      reflect x y = cong₂ diff (cong φ (sym (-Distₗ 2 2 x y))
        ∙ neg (x ⌣ₖ y))
        (cong red (sign x y) ∙ neg' (terms x y)) ∙ flip (F x y) (G x y)

      exchange : (x y : X) → D x y ≡ D y x
      exchange x y = cong₂ diff (cong φ (commute22 x y)) (cong red (swap x y))

      first : PT.∥ ((a : S₊ 2) (y : X) → D (s a) y ≡ refl) ∥₁
      first = PT.map (λ v a y →
        cong (sym (F (s a) y) ∙_) (cong red (line (s a) y (v a)) ∙ sym (test a y))
          ∙ lCancel (F (s a) y)) vanish

  abstract
    formula : PT.∥ ((x y : X) → F x y ≡ G x y) ∥₁
    formula = PT.rec PT.squash₁ (λ p → PT.map
      (λ e x y → cancel (F x y) (G x y) (e x y ∙ reflect x y))
      (Pair.even T cn lvl D p (λ x a → exchange x (s a) ∙ p a x))) first

module Cartan (h : ThreeLaw) where
  open With h using (odd; additive)
  module W = Work Y c l period (fst odd) reduce
    (reverse Y 4 (fst odd) (snd odd) additive) signed (On.line h)
  open W public using (F; G; formula)
