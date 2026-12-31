{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaClassReading where

-- A Toda readout with only a homotopy class as the left entry.
-- The two indeterminacy groups need only vanish after the given test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
import HigherStems.Toda as Toda
import StemSeven.EtaPre as Pre
import TodaCoset
open S using (∣_∣₂)

module At {m n : ℕ} {C D : Pointed₀} {W : Group₀}
  (a : S.∥ C →∙ D ∥₂) (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n))
  (test : GroupHom (π'Gr (suc m) D) W)
  (left : (u : fst (π'Gr (suc n) D)) → isInKer test (fst (Pre.With.At.by h D) u))
  (right : (f : C →∙ D) → ∣ f ∣₂ ≡ a →
    (v : fst (π'Gr (suc m) C)) → isInKer test (fst (π'∘∙Hom (suc m) f) v)) where

  Witness = Σ[ f ∈ (C →∙ D) ] Σ[ p ∈ ∣ f ∣₂ ≡ a ] Toda.Bracket.Candidate f g h
  private
    module V = GroupStr (snd W)
    read : Witness → fst W
    read (_ , _ , x , _) = fst test x

    module For (f : C →∙ D) (p : ∣ f ∣₂ ≡ a) where
      module R = TodaCoset.For.Read f g h test left (right f p)

      abstract
        same : (c : Toda.Bracket.Candidate f g h) (d : Witness) →
          fst test (fst c) ≡ read d
        same c (u , q , d) = T.rec (V.is-set _ _) (λ e →
          R.independent c (fst d , subst (λ v → Toda.Bracket.Member v g h (fst d)) e (snd d)))
          (Iso.fun S.PathIdTrunc₀Iso (q ∙ sym p))

  value : T.∥ Witness ∥₁ → fst W
  value = T.rec→Set V.is-set read (λ { (f , p , c) → For.same f p c })

  abstract
    computes : (w : T.∥ Witness ∥₁) (f : C →∙ D) (p : ∣ f ∣₂ ≡ a)
      (x : fst (π'Gr (suc m) D)) → Toda.Bracket.Member f g h x → value w ≡ fst test x
    computes w f p x t = cong value (T.squash₁ w T.∣ f , p , x , t ∣₁)
