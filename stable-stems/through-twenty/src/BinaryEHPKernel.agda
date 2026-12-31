{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryEHPKernel where

-- A finite exponent one degree up and cancellation on the second
-- fibre suffice to descend a binary kernel class to a suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Inverse)
open import ThreeByThree using (send; Period)
import LoopHopf
import EtaAdjointBoundary
import BinaryObstruction
open IsGroupHom

module At (X Y : Pointed₀) where
  module L = LoopHopf.Between X Y
  A = Susp∙ (typ X)
  B = Susp∙ (typ Y)

  module On (h : L.James) (j : X →∙ π'LES.fib h)
    (triangle : (x : typ X) → fst (fst j x) ≡ fst L.σ x)
    (n : ℕ) where
    module J = L.With h j triangle (suc n)
    module D = π'LES j
    module F = J.F
    G = π'Gr (2 + n) A
    H = L.H h (suc n)
    W = π'Gr n D.fib
    NoTwo = (x : fst W) → Period 2 W x → x ≡ 1π' (suc n)
    private
      module U = L.Source (suc n)
      module V = L.Target (suc n)
      module Boundary = EtaAdjointBoundary.On {X = B} h
      T₀ = π'Gr (suc n) F.fib
      f = compGroupHom J.project U.up
      abstract
        image : (z : fst G) → isInKer H z → isInIm f z
        image z t = T.map (λ { (v , e) → v , cong (fst U.up) e ∙ Iso.sec J.adj z })
          (F.Ker-A→B⊂Im-fib→A (suc n) (fst U.down z)
            (isoFunInjective (fst V.adj) _ _ (t ∙ sym (pres1 (snd V.up)))))

    module With (no-two : NoTwo) (k r : ℕ)
      (bound : (v : π' (4 + n) B) → Period ((2 ^ k) · suc (2 · r)) (π'Gr (3 + n) B) v) where
      private
        m = (2 ^ k) · suc (2 · r)
        abstract
          kernel : (v : fst T₀) → isInKer f v → Period m T₀ v
          kernel v q = T.rec (S.squash₂ _ _) (λ { (z , e) →
            cong (pos m ℤ[ T₀ ]·_) (sym e) ∙ send {n = m} (Boundary.δ (suc n)) z (bound z) })
            (Boundary.exact (suc n) v (isoFunInjective J.adj _ _ (q ∙ sym (pres1 (snd U.up)))))
        module Ob = BinaryObstruction.Along J.include (D.B→fib n) f
          (D.Ker-B→fib⊂Im-A→B n) (D.Im-A→B⊂Ker-B→fib n) no-two k r kernel

      abstract
        descend : (b : ℕ) → Inverse (suc (2 · r)) (2 ^ b) →
          (z : fst G) → isInKer H z → isInIm J.E (pos (2 ^ b) ℤ[ G ]· z) → isInIm J.E z
        descend b i z t m = T.rec2 T.squash₁ (λ { (v , e) (a , p) →
          T.map (λ { (x , q) → x , J.square x ∙ q ∙ e })
            (Ob.At.corrected b i v a (sym (J.square a) ∙ p ∙ cong (pos (2 ^ b) ℤ[ G ]·_) (sym e))) })
          (image z t) m

        cancel : ((x : π' (2 + n) X) → isInKer J.E x) →
          Inverse (suc (2 · r)) 2 → (z : fst G) → isInKer H z → Period 2 G z → z ≡ 1π' (3 + n)
        cancel zero i z t p = T.rec (S.squash₂ _ _) (λ { (x , q) → sym q ∙ zero x })
          (descend 1 i z t T.∣ 1π' (2 + n) , zero _ ∙ sym p ∣₁)
