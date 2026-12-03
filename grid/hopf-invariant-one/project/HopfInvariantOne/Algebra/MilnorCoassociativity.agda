{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorCoassociativity where

-- The full countable Milnor coproduct is coassociative as an equality
-- of actual free-polynomial substitutions.  The proof reduces generator
-- images to the checked Frobenius-twisted convolution theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorConvolution as CV

twoPower-agrees : (n : ℕ) → MP.twoPower n ≡ CF.twoPower n
twoPower-agrees zero = refl
twoPower-agrees (suc n) = cong₂ _+ℕ_ (twoPower-agrees n) (twoPower-agrees n)

module Powers {ℓ} (R : CommRing ℓ) where
  open Exponentiation R
  module Frob = CF.Powers R

  power-as-frobenius : (n : ℕ) (x : R .fst) → x ^ MP.twoPower n ≡ Frob.frobenius n x
  power-as-frobenius n x = cong (x ^_) (twoPower-agrees n)
    ∙ sym (Frob.frobenius-is-power n x)

module InSlots (S : Type₀) where
  R = M.TensorRing S
  open CommRingStr (R .snd)
  module T = M.Slots S
  module C = CV.Construction R (CP.two-zero (S × ℕ))
  module Frob = C.F
  open Powers R using (power-as-frobenius)

  tail-convolution : (l r : S) (n k : ℕ)
    → T.deltaTail l r n k
      ≡ C.diagonal n (λ i j → Frob.frobenius (j +ℕ k) (T.ξ l i) · T.ξ r (j +ℕ k))
  tail-convolution l r zero k =
    cong (_· T.ξ r k) (power-as-frobenius k (T.ξ l zero))
  tail-convolution l r (suc n) k = cong₂ _+_
    (cong (_· T.ξ r k) (power-as-frobenius k (T.ξ l (suc n))))
    (tail-convolution l r n (suc k)
      ∙ C.diagonal-cong n
        (λ i j → Frob.frobenius (j +ℕ suc k) (T.ξ l i) · T.ξ r (j +ℕ suc k))
        (λ i j → Frob.frobenius (suc j +ℕ k) (T.ξ l i) · T.ξ r (suc j +ℕ k))
        (λ i j → cong (λ z → Frob.frobenius z (T.ξ l i) · T.ξ r z) (Nat.+-suc j k)))

  delta-convolution : (l r : S) (n : ℕ)
    → T.deltaGenerator l r n ≡ C.convolution (T.ξ l) (T.ξ r) n
  delta-convolution l r n = tail-convolution l r n zero
    ∙ C.diagonal-cong n
      (λ i j → Frob.frobenius (j +ℕ 0) (T.ξ l i) · T.ξ r (j +ℕ 0))
      (λ i j → Frob.frobenius j (T.ξ l i) · T.ξ r j)
      (λ i j → cong (λ z → Frob.frobenius z (T.ξ l i) · T.ξ r z) (Nat.+-zero j))

module ConvolutionCongruence {ℓ} (R : CommRing ℓ)
  (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r) where
  open CommRingStr (R .snd)
  module C = CV.Construction R two-zero

  convolution-cong : (a b a' b' : ℕ → R .fst)
    → ((i : ℕ) → a i ≡ a' i) → ((j : ℕ) → b j ≡ b' j)
    → (n : ℕ) → C.convolution a b n ≡ C.convolution a' b' n
  convolution-cong a b a' b' pa pb n = C.diagonal-cong n
    (λ i j → C.F.frobenius j (a i) · b j)
    (λ i j → C.F.frobenius j (a' i) · b' j)
    (λ i j → cong₂ _·_ (cong (C.F.frobenius j) (pa i)) (pb j))

-- Naturality of the full coproduct expression under any ring map out of
-- a tensor polynomial algebra.  This will also support coface identities.
module HomConvolution {ℓ} {S : Type₀} (R : CommRing ℓ)
  (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (h : CommRingHom (M.TensorRing S) R) where
  open CommRingStr (R .snd)
  module A = CommRingStr (M.TensorRing S .snd)
  module T = M.Slots S
  module D = InSlots S
  module C = CV.Construction R two-zero
  module H = IsCommRingHom (h .snd)

  diagonal-image : (n : ℕ) (f : ℕ → ℕ → M.TensorRing S .fst)
    → h .fst (D.C.diagonal n f) ≡ C.diagonal n (λ i j → h .fst (f i j))
  diagonal-image zero f = refl
  diagonal-image (suc n) f = H.pres+ (f (suc n) 0)
    (D.C.diagonal n (λ i j → f i (suc j)))
    ∙ cong (h .fst (f (suc n) 0) +_) (diagonal-image n (λ i j → f i (suc j)))

  delta-image : (l r : S) (n : ℕ)
    → h .fst (T.deltaGenerator l r n)
      ≡ C.convolution (λ i → h .fst (T.ξ l i)) (λ j → h .fst (T.ξ r j)) n
  delta-image l r n = cong (h .fst) (D.delta-convolution l r n)
    ∙ diagonal-image n (λ i j → D.Frob.frobenius j (T.ξ l i) A.· T.ξ r j)
    ∙ C.diagonal-cong n
      (λ i j → h .fst (D.Frob.frobenius j (T.ξ l i) A.· T.ξ r j))
      (λ i j → C.F.frobenius j (h .fst (T.ξ l i)) · h .fst (T.ξ r j))
      (λ i j → H.pres· (D.Frob.frobenius j (T.ξ l i)) (T.ξ r j)
        ∙ cong (_· h .fst (T.ξ r j))
            (CF.HomPowers.preserves-frobenius h j (T.ξ l i)))

private
  two-zero₃ = CP.two-zero (F.Fin 3 × ℕ)
  module D₃ = InSlots (F.Fin 3)
  module C₃ = CV.Construction M.C³ two-zero₃
  module Cong₃ = ConvolutionCongruence M.C³ two-zero₃
  module Left = HomConvolution {S = F.Fin 2} M.C³ two-zero₃ (MC.coface F.zero)
  module Right = HomConvolution {S = F.Fin 2} M.C³ two-zero₃ (MC.coface F.one)

left-iterated-image : (n : ℕ)
  → MC.coface F.zero .fst (M.Two.deltaGenerator F.zero F.one n)
    ≡ C₃.convolution (C₃.convolution (M.Three.ξ F.zero) (M.Three.ξ F.one))
        (M.Three.ξ F.two) n
left-iterated-image n = Left.delta-image F.zero F.one n
  ∙ Cong₃.convolution-cong
    (λ i → MC.coface F.zero .fst (M.Two.ξ F.zero i))
    (λ j → MC.coface F.zero .fst (M.Two.ξ F.one j))
    (C₃.convolution (M.Three.ξ F.zero) (M.Three.ξ F.one)) (M.Three.ξ F.two)
    (λ i → MC.Coface.ξ-image F.zero F.zero i ∙ D₃.delta-convolution F.zero F.one i)
    (MC.Coface.ξ-image F.zero F.one) n

right-iterated-image : (n : ℕ)
  → MC.coface F.one .fst (M.Two.deltaGenerator F.zero F.one n)
    ≡ C₃.convolution (M.Three.ξ F.zero)
        (C₃.convolution (M.Three.ξ F.one) (M.Three.ξ F.two)) n
right-iterated-image n = Right.delta-image F.zero F.one n
  ∙ Cong₃.convolution-cong
    (λ i → MC.coface F.one .fst (M.Two.ξ F.zero i))
    (λ j → MC.coface F.one .fst (M.Two.ξ F.one j))
    (M.Three.ξ F.zero) (C₃.convolution (M.Three.ξ F.one) (M.Three.ξ F.two))
    (MC.Coface.ξ-image F.one F.zero)
    (λ j → MC.Coface.ξ-image F.one F.one j ∙ D₃.delta-convolution F.one F.two j) n

generator-coassociativity : (n : ℕ)
  → MC.coface F.zero .fst (M.Two.deltaGenerator F.zero F.one n)
    ≡ MC.coface F.one .fst (M.Two.deltaGenerator F.zero F.one n)
generator-coassociativity n = left-iterated-image n
  ∙ C₃.convolution-associative (M.Three.ξ F.zero) (M.Three.ξ F.one) (M.Three.ξ F.two) n
  ∙ sym (right-iterated-image n)

-- Equality for every polynomial, including the coefficient, negative,
-- ring-law, and truncation constructors handled by the universal HIT
-- eliminator.  This is the actual full Milnor coproduct coassociativity.
coassociativity : (p : M.MilnorRing .fst)
  → MC.coface F.zero .fst (M.coproduct .fst p)
    ≡ MC.coface F.one .fst (M.coproduct .fst p)
coassociativity = CP.hom-agreement (MC.coface F.zero ∘cr M.coproduct)
  (MC.coface F.one ∘cr M.coproduct) (λ _ → refl)
  (λ n → generator-coassociativity (suc n))
