{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BoundaryRepresentative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module ΩLES; module π'LES)

module Connecting {A B : Pointed₀} (f : A →∙ B) (n : ℕ) where
  private
    module L = π'LES f
    δ = fst (ΩLES.ΩB→Ω^fibf f (suc n))
    to-loops = Iso.fun (IsoSphereMapΩ {A = B} (suc (suc n)))
    from-loops = Iso.inv (IsoSphereMapΩ {A = L.fib} (suc n))

  representative : (S₊∙ (suc (suc n)) →∙ B) → S₊∙ (suc n) →∙ L.fib
  representative w = from-loops (δ (to-loops w))

  -- π'LES transports the loop-space connecting map along π ≅ π'.
  -- On a representative this inserts two constant-family transports.
  represents : (w : S₊∙ (suc (suc n)) →∙ B)
    → fst (L.B→fib n) ST.∣ w ∣₂ ≡ ST.∣ representative w ∣₂
  represents w = cong ST.∣_∣₂ (λ i →
    from-loops (transportRefl (δ (transportRefl (to-loops w) i)) i))

  module Chart {C : Pointed₀} (e : L.fib ≃∙ C) where
    on-chart : (S₊∙ (suc (suc n)) →∙ B) → S₊∙ (suc n) →∙ C
    on-chart w = ≃∙map e ∘∙ representative w

    represents-on-chart : (w : S₊∙ (suc (suc n)) →∙ B)
      → fst (fst (π'Iso n e)) (fst (L.B→fib n) ST.∣ w ∣₂) ≡ ST.∣ on-chart w ∣₂
    represents-on-chart w = cong (fst (fst (π'Iso n e))) (represents w)

    module Multiple (w : S₊∙ (suc (suc n)) →∙ B) (k : ℕ) where
      private
        b = fst (L.B→fib n) ST.∣ w ∣₂
        q = π'Iso n e
        h = GroupEquiv→GroupHom q

        comparison : fst h (pos k ℤ[ π'Gr n L.fib ]· b)
          ≡ ST.∣ pinchMultiple k (on-chart w) ∣₂
        comparison = homPresℤ· h b (pos k)
          ∙ cong (pos k ℤ[ π'Gr n C ]·_) (represents-on-chart w)
          ∙ pinchMultiple-class n k (on-chart w)

      NullOnChart : Type₀
      NullOnChart = T.∥ pinchMultiple k (on-chart w) ≡ const∙ (S₊∙ (suc n)) C ∥₁

      ZeroInFibre : Type₀
      ZeroInFibre = (pos k ℤ[ π'Gr n L.fib ]· b) ≡ 1π' (suc n) {A = L.fib}

      zero→null : ZeroInFibre → NullOnChart
      zero→null p = Iso.fun ST.PathIdTrunc₀Iso
        (sym comparison ∙ cong (fst h) p ∙ IsGroupHom.pres1 (snd h))

      null→zero : NullOnChart → ZeroInFibre
      null→zero p = sym (retEq (fst q) _)
        ∙ cong (invEq (fst q))
          (comparison ∙ Iso.inv ST.PathIdTrunc₀Iso p ∙ sym (IsGroupHom.pres1 (snd h)))
        ∙ retEq (fst q) _
