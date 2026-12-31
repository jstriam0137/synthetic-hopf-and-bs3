{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackMark where

-- Markings of tracks between unpointed maps to an Eilenberg–Mac Lane
-- space. Joining tracks and adding them both add their measured changes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import PointwiseAdem using (add)
open import EMTrackTest using (module At; module F)
open import AdamsTerms using (H)
import R43FoldClasses as Classes
import BinaryTrackMark as Bits
open IsGroupHom

import SqFreeLoops

module Over (k : ℕ) (X : Pointed₀) where
  module A = At k
  module D = A.D
  open D using (n; B)
  open D.On X using (Track; difference; before; after)
  U = typ X → B
  origin : U
  origin _ = 0ₖ (suc n)
  join : {a b c : U} → Track a b → Track b c → Track a c
  join p q x = p x ∙ q x
  plus : U → U → U
  plus a b x = add (suc n) (a x) (b x)

  private
    abstract
      total : {a b c d : B} (p p′ : a ≡ b) (q q′ : c ≡ d) →
        D.δ (cong₂ (add (suc n)) p q) (cong₂ (add (suc n)) p′ q′) ≡
          add n (D.δ p p′) (D.δ q q′)
      total {a} {b} {c} {d} p p′ q q′ = cong (SqFreeLoops.L.val n)
        (sym (cong-∙ plus₀ (sym t) t′))
        ∙ SqFreeLoops.L.plus n (cong fst (sym t ∙ t′)) (cong snd (sym t ∙ t′))
        ∙ cong₂ (add n) (cong (SqFreeLoops.L.val n) (cong-∙ fst (sym t) t′))
                        (cong (SqFreeLoops.L.val n) (cong-∙ snd (sym t) t′))
        where
        plus₀ : B × B → B
        plus₀ w = add (suc n) (fst w) (snd w)
        t t′ : Path (B × B) (a , c) (b , d)
        t i = p i , q i
        t′ i = p′ i , q′ i

  module AtTest (ψ : AbGroupHom (H X n) Scalars) where
    open A.On X ψ using (read; compose)
    Mark : U → U → Type
    Mark a b = Bits.Mark (read {a} {b})
    Null : U → Type
    Null a = Mark a origin
    module Pair (a b : U) = Bits.On (read {a} {b}) compose
    abstract
      level : (a b : U) → isSet (Mark a b)
      level a b = Bits.level (read {a} {b})

      fixed : {a b : U} → Track a b → Mark a b
      fixed {a} {b} = Pair.fixed a b

      silent : {a b : U} → ((x : fst (H X n)) → fst ψ x ≡ false) →
        T.∥ Track a b ∥₁ → Mark a b
      silent vanishes h = (λ _ → false) , h , λ p q →
        sym (cong (F._+ false) (vanishes (difference p q)) ∙ F.+IdR false)

      connect : {a b c : U} → Mark a b → Mark b c → Mark a c
      connect {a} {b} {c} u v = Pair.both a c u v join (λ p p′ q q′ →
        compose (join p q) (join p′ q) (join p′ q′)
        ∙ cong₂ F._+_ (cong (fst ψ) (after p p′ q)) (cong (fst ψ) (before p′ q q′)))

      sum : {a b c d : U} → Mark a b → Mark c d → Mark (plus a c) (plus b d)
      sum {a} {b} {c} {d} u v = Pair.both (plus a c) (plus b d) u v
        (λ p q x → cong₂ (add (suc n)) (p x) (q x)) (λ p p′ q q′ →
          cong (fst ψ) (cong (D.class X) (funExt λ x → total (p x) (p′ x) (q x) (q′ x))
            ∙ Classes.On.In.plus X k (λ x → D.δ (p x) (p′ x)) (λ x → D.δ (q x) (q′ x)))
          ∙ pres· (snd ψ) (difference p p′) (difference q q′))
