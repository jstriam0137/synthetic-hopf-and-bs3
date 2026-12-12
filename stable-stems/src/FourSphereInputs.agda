{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourSphereInputs where

-- Evaluate a family one sphere at a time. The four restrictions to the
-- axes need not be equipped with higher comparison data at their overlaps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Pointed.Homogeneous
  using (isHomogeneous; isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base using (IsoΩSphereMap; Ω→SphereMapId2)
open import Cubical.Data.Nat.Base using (ℕ)

module Slice (n : ℕ) (Y : Pointed₀) (h : isHomogeneous Y) where
  private
    e = IsoΩSphereMap {A = Y} n

  module At (f : S₊ n → typ Y) (p : f (ptSn n) ≡ pt Y) where
    abstract
      cell : typ ((Ω^ n) Y)
      cell = Iso.inv e (f , p)

      unfold-cell : Iso.fun e cell ≡ (f , p)
      unfold-cell = Iso.sec e (f , p)

      close : ((x : S₊ n) → f x ≡ pt Y) → cell ≡ pt ((Ω^ n) Y)
      close r = isoFunInjective e _ _ (Iso.sec e (f , p)
        ∙ →∙Homogeneous≡ h (funExt r) ∙ sym (Ω→SphereMapId2 n {A = Y}))

      open-cell : cell ≡ pt ((Ω^ n) Y) → (x : S₊ n) → f x ≡ pt Y
      open-cell q x = cong (λ g → fst g x)
        (sym (Iso.sec e (f , p)) ∙ cong (Iso.fun e) q ∙ Ω→SphereMapId2 n {A = Y})

module Four (Y : Pointed₀) (h : isHomogeneous Y)
  (f : S₊ 3 → S₊ 3 → S₊ 3 → S₊ 3 → typ Y)
  (first : (b c d : S₊ 3) → f (ptSn 3) b c d ≡ pt Y)
  (second : (a c d : S₊ 3) → f a (ptSn 3) c d ≡ pt Y)
  (third : (a b d : S₊ 3) → f a b (ptSn 3) d ≡ pt Y)
  (fourth : (a b c : S₊ 3) → f a b c (ptSn 3) ≡ pt Y) where

  private
    module A (b c d : S₊ 3) = Slice.At 3 Y h (λ a → f a b c d) (first b c d)
    module B (c d : S₊ 3) = Slice.At 3 ((Ω^ 3) Y) (isHomogeneousPath _ _)
      (λ b → A.cell b c d) (A.close (ptSn 3) c d (λ a → second a c d))
    module C (d : S₊ 3) = Slice.At 3 ((Ω^ 6) Y) (isHomogeneousPath _ _)
      (λ c → B.cell c d) (B.close (ptSn 3) d (λ b → A.close b (ptSn 3) d (λ a → third a b d)))
    module D = Slice.At 3 ((Ω^ 9) Y) (isHomogeneousPath _ _)
      C.cell (C.close (ptSn 3) (λ c → B.close c (ptSn 3) (λ b → A.close b c (ptSn 3) (λ a → fourth a b c))))

  value : typ ((Ω^ 12) Y)
  value = D.cell

  Null : Type₀
  Null = (a b c d : S₊ 3) → f a b c d ≡ pt Y

  abstract
    evaluate : Null → value ≡ pt ((Ω^ 12) Y)
    evaluate r = D.close λ d → C.close d λ c → B.close c d λ b →
      A.close b c d (λ a → r a b c d)

    reconstruct : value ≡ pt ((Ω^ 12) Y) → Null
    reconstruct p a b c d =
      A.open-cell b c d (B.open-cell c d (C.open-cell d (D.open-cell p d) c) b) a
