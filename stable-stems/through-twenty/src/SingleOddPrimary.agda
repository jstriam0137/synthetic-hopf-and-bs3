{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SingleOddPrimary where

-- If only one odd prime can occur in the image of 2ʳ, that
-- image is exactly the corresponding primary subgroup. Neither
-- a bound on the height of that subgroup nor a basis is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (¬-<-zero; pred-≤-pred)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import Cubical.Algebra.AbGroup.Base
open import StemSeven.TorsionTransfer using (module Torsion; Inverse)
open import GeneratedFrames using (Generated)
open import DyadicPowers using (module At)
open import DyadicScale using (doubles)
open import ThreeByThree using (Period)
open import PrimaryVanishing using (Free)
open import PrimeTransfer using (Reduced)
open import PrimeUnits using (Prime)
import OddSupport
import OddComplement
import PrimeSupport
import DyadicSplitting

module For (V : AbGroup ℓ-zero) (r q : ℕ) (u : Inverse q 2) where
  module A = AbGroupStr (snd V)
  open DyadicSplitting.For V r using (G; Halves; L; Cancels; finite-cancel)
  open At V
  module P = PrimeSupport.At {G} A.+Comm q
  module M = Torsion G A.+Comm q
  module Q = P.Q
  private module O = OddSupport.For.Contained V r q u
  Outside : Type
  Outside = (i : ℕ) → Prime (3 + i) → ((3 + i) ≡ q) ⊎ Free (3 + i) G

  module OnImage (cancel : Cancels)
    (exponent : T.∥ Σ[ t ∈ ℕ ] ((x : fst V) → Period (suc (2 · t)) G (D r x)) ∥₁)
    (outside : Outside) where
    private
      cases : (x : fst G) (p : ℕ) → Prime p → (p ≡ q) ⊎ P.Clear p (D r x)
      cases x zero a = Empty.rec (¬-<-zero (fst a))
      cases x 1 a = Empty.rec (¬-<-zero (pred-≤-pred (fst a)))
      cases x 2 a = inr λ n t → cancel _ T.∣ fst (Torsion.scale G A.+Comm n) x ,
        homPresℤ· (mul r) x (pos n) ∣₁ (doubles G 1 _ ∙ t)
      cases x (suc (suc (suc i))) a with outside i a
      ... | inl e = inl e
      ... | inr h = inr (P.free (3 + i) h (D r x))

      abstract
        primary : (x : fst L) → Q.Primary (fst x)
        primary (z , h) = T.rec2 T.squash₁ (λ { (t , e) (x , p) → subst Q.Primary p
          (P.For.primary (D r x) (cases x) (2 · t) (e x)) }) exponent h

    chart : GroupEquiv Q.group L
    fst chart = isoToEquiv (iso (λ x → fst x , O.hit (fst x) (snd x))
      (λ x → fst x , primary x) (λ _ → Σ≡Prop (λ _ → T.squash₁) refl)
      (λ _ → Σ≡Prop (λ _ → T.squash₁) refl))
    snd chart = makeIsGroupHom (λ _ _ → Σ≡Prop (λ _ → T.squash₁) refl)

    simple : Reduced q G → GroupEquiv M.group L
    simple h = compGroupEquiv (Q.chart h) chart

  module Given (gen : Generated V) (divide : Halves) =
    OnImage (finite-cancel gen divide) (OddComplement.For.Bound.exponent V r gen divide)
