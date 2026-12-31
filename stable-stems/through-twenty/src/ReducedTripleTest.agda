{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReducedTripleTest where

-- A common restriction test for functions reduced in three variables.
-- Each variable is compared to the sphere after currying the other two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import StemSeven.JamesDimension using (section-connectivity)
open import TernaryBottomTest using (Cubic; module Mapping)
import TernaryLongTest

Test : (X : Pointed₀) (d k : ℕ) (s : S₊ d → typ X) → Type₁
Test X d k s = (M : Pointed₀) → isOfHLevel (suc k) (typ M) → Cubic M →
  (v : typ X → typ M) → ((a : S₊ d) → v (s a) ≡ pt M) →
  T.∥ ((x : typ X) → v x ≡ pt M) ∥₁

module On (X : Pointed₀) (d k l h : ℕ) (s : S₊ d → typ X) (s₀ : s (pt (S₊∙ d)) ≡ pt X)
  (c : isConnected (suc d) (typ X))
  (fit : suc d + l ≡ h) (fit′ : suc d + k ≡ suc l)
  (test : Test X d k s) (Y : Pointed₀) (level : isOfHLevel h (typ (Ω Y)))
  (t : Cubic (Ω Y)) (conn : isConnected (suc ((suc d + d) + d)) (typ (Ω Y))) where
  private
    Z = typ (Ω Y)
    K = typ X
    o = pt X
    S = S₊∙ d

    module Grow (A B : Pointed₀) (a : isConnected (suc d) (typ A)) (b : isConnected (suc d) (typ B))
      (f : K → typ A → typ B → Z)
      (p : (x : K) (y : typ A) → f x y (pt B) ≡ refl)
      (q : (x : K) (z : typ B) → f x (pt A) z ≡ refl) where
      private
        U = B →∙ Ω Y ∙
        M = A →∙ U ∙
        H : K → typ M
        H x = (λ y → f x y , p x y) ,
          →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (q x))

        height : isOfHLevel (suc k) (typ M)
        height = isConnected→∙ {A = A} {B = U} (suc d) k a
          (subst (λ j → isOfHLevel j (typ U)) (sym fit′)
            (isConnected→∙ {A = B} {B = Ω Y} (suc d) l b
              (subst (λ j → isOfHLevel j Z) (sym fit) level)))
        law : Cubic M
        law = Mapping.cubic A U (isHomogeneous→∙ (isHomogeneousPath _ _))
          (Mapping.cubic B (Ω Y) (isHomogeneousPath _ _) t)
      abstract
        go : ((x : S₊ d) (y : typ A) (z : typ B) → f (s x) y z ≡ refl) →
          T.∥ ((x : K) (y : typ A) (z : typ B) → f x y z ≡ refl) ∥₁
        go small = T.map (λ r x y z → cong (λ g → fst (fst g y) z) (r x))
          (test M height law H λ u → →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
            (funExt λ y → →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (small u y))))

  abstract
    vanish : (f : K → K → K → Z)
      (a : (y z : K) → f o y z ≡ refl)
      (b : (x z : K) → f x o z ≡ refl)
      (u : (x y : K) → f x y o ≡ refl) →
      T.∥ ((x y z : K) → f x y z ≡ refl) ∥₁
    vanish f a b u = T.rec T.squash₁ (λ p → T.rec T.squash₁
      (λ q → T.rec T.squash₁ (λ r → Left.go (λ x y z → r y x z))
        (Mid.go λ y x z → q z x y))
      (Right.go λ z x y → p x y z))
      (sphere d (λ x → (y z : S₊ d) → rel x y z)
        (λ x → section-connectivity d (sphere d) (suc d) (λ y → (z : S₊ d) → rel x y z)
          (λ y → section-connectivity d (sphere d) (suc d + d) (rel x y)
            (λ z → isConnectedPath ((suc d + d) + d) conn _ _))))
      where
      rel : S₊ d → S₊ d → S₊ d → Type₀
      rel x y z = f (s x) (s y) (s z) ≡ refl
      module Left = Grow X X c c f u b
      module Mid = Grow S X (sphereConnected d) c
        (λ y x z → f (s x) y z) (λ y x → u (s x) y)
        (λ y z → cong (λ x → f x y z) s₀ ∙ a y z)
      module Right = Grow S S (sphereConnected d) (sphereConnected d)
        (λ z x y → f (s x) (s y) z)
        (λ z x → cong (λ y → f (s x) y z) s₀ ∙ b (s x) z)
        (λ z y → cong (λ x → f x (s y) z) s₀ ∙ a (s y) z)

module Eight (e : TernaryLongTest.Comparison) (Y : Pointed₀)
  (c : isConnected 28 (typ (Ω Y))) (l : isOfHLevel 29 (typ (Ω Y))) (t : Cubic (Ω Y)) where
  private
    test : Test (coHomK-ptd 8) 8 12 Tr.∣_∣ₕ
    test = TernaryLongTest.Over.Given.trivial e
  open On (coHomK-ptd 8) 8 12 20 29 Tr.∣_∣ₕ refl (isConnectedKn 7)
    refl refl test Y l t (isConnectedSubtr 26 2 c) public

module Nine (Y : Pointed₀) (c : isConnected 29 (typ (Ω Y))) (l : isOfHLevel 30 (typ (Ω Y)))
  (t : Cubic (Ω Y)) where
  private
    test : Test (coHomK-ptd 9) 9 11 Tr.∣_∣ₕ
    test M h _ v p = T.∣ Tr.elim (λ x → isOfHLevelPath' 11 h _ _) p ∣₁
  open On (coHomK-ptd 9) 9 11 20 30 Tr.∣_∣ₕ refl (isConnectedKn 8)
    refl refl test Y l t c public
