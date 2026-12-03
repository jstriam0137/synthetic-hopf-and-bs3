{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorNormalizedHomotopyFaces where

-- Exact interaction of the normalized bar homotopy with every actual
-- face. A nonempty coefficient shifts the face index by one; a unit
-- coefficient contributes only through the first face. Summing gives
-- the two basis identities needed for the contraction.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorNormalizedHomotopy as Homotopy
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum

module ZeroSum {ℓ} (G : AbGroup ℓ) where
  private
    module GS = AbGroupStr (G .snd)
    module S = Sum.Summation G

  sum-zero : (k : ℕ) (f : Fin.Fin k → G .fst)
    → ((i : Fin.Fin k) → f i ≡ GS.0g) → S.sumFin k f ≡ GS.0g
  sum-zero zero f vanish = refl
  sum-zero (suc k) f vanish = cong₂ GS._+_ (vanish Fin.zero)
    (sum-zero k (λ i → f (Fin.suc i)) (λ i → vanish (Fin.suc i))) ∙ GS.+IdL GS.0g

module Construction (n : ℕ) where
  module H = Homotopy.Construction n
  module C = H.C
  module N = H.N
  private
    module G (q : ℕ) = AbGroupStr (N.At.Group q .snd)
    module S (q : ℕ) = Sum.Summation (N.At.Group q)

  nonempty-face : (q : ℕ) (i : Fin.Fin (suc (suc q)))
    (w : N.Word (suc q)) (a : Product.Nonempty n)
    → H.homotopy q .fst (C.face q i .fst
        (N.At.inclusion (suc q) w .fst (Squarefree.monomial n (a .fst))))
      ≡ C.face (suc q) (Fin.suc i) .fst (N.At.generator (suc (suc q)) (a , w))
  nonempty-face q Fin.zero (b , w) a = H.on-product q w a b
    ∙ sym (C.face-generator (suc q) (Fin.suc Fin.zero) (a , b , w))
  nonempty-face q (Fin.suc i) w a = H.on-maybe-nonempty q a (C.F.tailFace q i w)
    ∙ sym (C.face-generator (suc q) (Fin.suc (Fin.suc i)) (a , w))

  unit-first : (q : ℕ) (w : N.Word (suc q))
    → H.homotopy q .fst (C.face q Fin.zero .fst (N.At.generator (suc q) w))
      ≡ N.At.generator (suc q) w
  unit-first q (a , w) = cong (H.homotopy q .fst) (C.face-generator q Fin.zero (a , w))
    ∙ H.on-nonempty q w a

  unit-later : (q : ℕ) (i : Fin.Fin (suc q)) (w : N.Word (suc q))
    → H.homotopy q .fst (C.face q (Fin.suc i) .fst (N.At.generator (suc q) w))
      ≡ G.0g (suc q)
  unit-later q i w = cong (H.homotopy q .fst) (C.face-generator q (Fin.suc i) w)
    ∙ H.on-maybe-unit q (C.F.tailFace q i w)

  nonempty-positive : (q : ℕ) (w : N.Word (suc q)) (a : Product.Nonempty n)
    → C.differential (suc q) .fst (H.homotopy (suc q) .fst
        (N.At.inclusion (suc q) w .fst (Squarefree.monomial n (a .fst))))
      ≡ G._+_ (suc q) (N.At.inclusion (suc q) w .fst (Squarefree.monomial n (a .fst)))
          (H.homotopy q .fst (C.differential q .fst
            (N.At.inclusion (suc q) w .fst (Squarefree.monomial n (a .fst)))))
  nonempty-positive q w a = cong (C.differential (suc q) .fst) (H.on-nonempty (suc q) w a)
    ∙ cong₂ (G._+_ (suc q)) (C.face-generator (suc q) Fin.zero (a , w))
      (S.sum-cong (suc q) (suc (suc q))
        (λ i → C.face (suc q) (Fin.suc i) .fst (N.At.generator (suc (suc q)) (a , w)))
        (λ i → H.homotopy q .fst (C.face q i .fst
          (N.At.inclusion (suc q) w .fst (Squarefree.monomial n (a .fst)))))
        (λ i → sym (nonempty-face q i w a))
        ∙ sym (Sum.HomSummation.preserves-sum (H.homotopy q) (suc (suc q))
          (λ i → C.face q i .fst (N.At.inclusion (suc q) w .fst (Squarefree.monomial n (a .fst))))))

  nonempty-zero : (a : Product.Nonempty n)
    → C.differential zero .fst (H.homotopy zero .fst
        (N.At.inclusion zero tt .fst (Squarefree.monomial n (a .fst))))
      ≡ N.At.inclusion zero tt .fst (Squarefree.monomial n (a .fst))
  nonempty-zero a = cong (C.differential zero .fst) (H.on-nonempty zero tt a)
    ∙ cong₂ (G._+_ zero) (C.face-generator zero Fin.zero (a , tt))
      (cong (λ z → G._+_ zero z (G.0g zero)) (C.face-generator zero (Fin.suc Fin.zero) (a , tt))
        ∙ G.+IdL zero (G.0g zero))
    ∙ G.+IdR zero (N.At.inclusion zero tt .fst (Squarefree.monomial n (a .fst)))

  unit-positive : (q : ℕ) (w : N.Word (suc q))
    → H.homotopy q .fst (C.differential q .fst (N.At.generator (suc q) w))
      ≡ N.At.generator (suc q) w
  unit-positive q w = Sum.HomSummation.preserves-sum (H.homotopy q) (suc (suc q))
    (λ i → C.face q i .fst (N.At.generator (suc q) w))
    ∙ cong₂ (G._+_ (suc q)) (unit-first q w)
      (ZeroSum.sum-zero (N.At.Group (suc q)) (suc q)
        (λ i → H.homotopy q .fst (C.face q (Fin.suc i) .fst (N.At.generator (suc q) w)))
        (λ i → unit-later q i w))
    ∙ G.+IdR (suc q) (N.At.generator (suc q) w)
