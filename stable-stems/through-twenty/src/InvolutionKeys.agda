{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module InvolutionKeys where

-- Finite coordinates for the subgroup killed by two, compatible
-- with products and with passage through a monomorphism.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; source-bound; image-via)
open import StemThree.BoundTransfers using (fin-bound)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import FiniteKernelLift using (Family)
open import PeriodCharts using (period)
open import KernelLabels using (restricted)
import CyclicPrimaryLine
open IsGroupHom

record Keys (K : Group₀) (n : ℕ) : Type₀ where
  constructor keys
  field
    values : Family n (fst K)
    two : (i : Fin n) → Period 2 K (fst values i)
    cover : (x : fst K) → Period 2 K x → Σ[ i ∈ Fin n ] fst values i ≡ x
  at = fst values

private
  module Four = CyclicPrimaryLine.With {G = C 4} 0 1 3 idGroupEquiv refl
  module Eight = CyclicPrimaryLine.With {G = C 8} 0 3 7 idGroupEquiv refl

two : Keys (C 2) 2
two = keys ((λ i → i) , (λ e → e)) (period 1 1) (λ x _ → x , refl)
four : Keys (C 4) 2
four = keys Four.family Four.member Four.cover
eight : Keys (C 8) 2
eight = keys Eight.family Eight.member Eight.cover

product : {K L : Group₀} {m n : ℕ} → Keys K m → Keys L n → Keys (K ⊕ L) (m · n)
product {K} {L} {m} {n} x y = keys (points , mono) orders complete
  where
  module X = Keys x
  module Y = Keys y
  d = factorEquiv {m} {n}
  points : Fin (m · n) → fst (K ⊕ L)
  points i = X.at (fst (invEq d i)) , Y.at (snd (invEq d i))
  mono : {i j : Fin (m · n)} → points i ≡ points j → i ≡ j
  mono {i} {j} p = sym (secEq d i) ∙ cong (fst d)
    (≡-× (snd X.values (cong fst p)) (snd Y.values (cong snd p))) ∙ secEq d j
  orders : (i : Fin (m · n)) → Period 2 (K ⊕ L) (points i)
  orders i = ≡-× (X.two _) (Y.two _)
  complete : (z : fst (K ⊕ L)) → Period 2 (K ⊕ L) z →
    Σ[ i ∈ Fin (m · n) ] points i ≡ z
  complete (u , v) t = let i , a = X.cover u (cong fst t)
                           j , b = Y.cover v (cong snd t)
    in fst d (i , j) , cong (λ z → X.at (fst z) , Y.at (snd z)) (retEq d (i , j)) ∙ ≡-× a b

module Along {K G : Group₀} {n : ℕ} (a : Keys K n) (c : Comm G)
  (d : GroupHom K G) (mono : isInjective d) where
  private
    module X = Keys a
    module A = Torsion G c 2
  family : Family n (fst A.group)
  family = (λ i → fst d (X.at i) , send {n = 2} d _ (X.two i)) ,
    λ p → snd X.values (isInjective→isMono d mono (cong fst p))

  abstract
    bound : {H : Group₀} (f : GroupHom G H) →
      ((x : fst G) → Period 2 G x → isInKer f x → isInIm d x) →
      Bound n (Ker (restricted c f 1))
    bound f cover l v = T.map (λ { (u , e) → u , λ i j p →
      kerGroup≡ (restricted c f 1) (kerGroup≡ A.scale (e i j p)) })
      (image-via (λ z → fst (fst z)) (λ i → fst d (X.at i))
        (λ { ((x , t) , k) → T.map (λ { (y , p) →
          let i , q = X.cover y (mono _ (homPresℤ· d y (pos 2) ∙ cong (pos 2 ℤ[ G ]·_) p ∙ t))
          in i , cong (fst d) q ∙ p }) (cover x t k) })
        (source-bound (λ i → fst d (X.at i)) (fin-bound n)) l v)
