{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ColumnTransport where

-- Compare the kernels represented by two finite presentations.
-- The old and new maps may read different numbers of generators.
import BinaryFrames
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; Bool→Type×; _and_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (_∷_; _++_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import SteenrodChains
open import SteenrodBasisCoverage
open import BinaryChainEvaluation
open import AdamsContraction
open Family
open IsGroupHom

module Equality {P : Profile} {u : ℕ} (X : Family P u) where
  private module A = G X
  abstract
    cancel : (x y : fst (group X)) → x A.+ y ≡ A.0g → y ≡ x
    cancel x y q = sym (BinaryFrames.ZeroSum.cancel (group X) (two X) x y q)

    equal : (a b : Chain) → True (isEmpty (parity (a ++ b))) → read X b ≡ read X a
    equal a b p = cancel _ _ (sym (Sum.append (group X) (term X) a b)
      ∙ Sum.Parity.cancel (group X) (two X) (term X) (a ++ b) p)

module At {P Q : Profile} {u : ℕ} (X : Family P u) (Y : Family Q u) (r : Rows)
  (d : AbGroupHom (group X) (group Y)) (action : Maps.Realizes X Y r d) where
  private
    module A = G X
    module B = G Y
  module Mono (s : Matrix)
    (test : (t : Key) → Basic P u t →
      True (all (basis Q u) (column r t) and isEmpty (parity (t ∷ apply s (column r t)))))
    (source : Generate X) (target : Extend Y) where
    private
      inv = target (group X) (two X) (λ t → read X (s t))
      e = fst inv
      abstract
        letter : (t : Key) → Basic P u t → fst e (fst d (term X t)) ≡ term X t
        letter t h = cong (fst e) (action t (fst h)) ∙ columns e (term Y) (term X) s
          (basis Q u) (λ i b → snd inv i (basic Q u i b)) l (fst passes)
          ∙ Equality.cancel X _ _ (Sum.Parity.cancel (group X) (two X) (term X)
              (t ∷ apply s l) (snd passes))
          where
          l : Chain
          l = column r t
          passes : True (all (basis Q u) l) × True (isEmpty (parity (t ∷ apply s l)))
          passes = Bool→Type× (all (basis Q u) l) (isEmpty (parity (t ∷ apply s l))) (test t h)

        recover : (x : fst (group X)) → fst e (fst d x) ≡ x
        recover = source (λ x → fst e (fst d x) ≡ x) (λ _ → A.is-set _ _)
          (cong (fst e) (pres1 (snd d)) ∙ pres1 (snd e))
          (λ x y a b → cong (fst e) (pres· (snd d) x y)
            ∙ pres· (snd e) (fst d x) (fst d y) ∙ cong₂ A._+_ a b) letter

    abstract
      injective : isInjective d
      injective x p = sym (recover x) ∙ cong (fst e) p ∙ pres1 (snd e)

  module From {R S : Profile} (V : Family R u) (W : Family S u)
    (a b : Rows) (f : AbGroupHom (group V) (group X)) (g : AbGroupHom (group W) (group Y))
    (hf : Maps.Realizes V X a f) (hg : Maps.Realizes W Y b g)
    (test : (t : Key) → Basic S u t →
      True (good R u t and (all (good P u) (column a t) and
        isEmpty (parity (column b t ++ apply (column r) (column a t))))))
    (monic : isInjective d) (source : Generate W) where
    private
      module C = G V
      abstract
        letter : (t : Key) → Basic S u t → fst d (fst f (term V t)) ≡ fst g (term W t)
        letter t h = cong (fst d) (hf t (valid R u t (fst passes)))
          ∙ columns d (term X) (term Y) (column r) (good P u)
              (λ i p → action i (valid P u i p)) l (fst proof)
          ∙ Equality.equal Y (column b t) (apply (column r) l) (snd proof) ∙ sym (hg t (fst h))
          where
          l : Chain
          l = column a t
          ok : Bool
          ok = isEmpty (parity (column b t ++ apply (column r) l))
          passes : True (good R u t) × True (all (good P u) l and ok)
          passes = Bool→Type× (good R u t) (all (good P u) l and ok) (test t h)
          proof : True (all (good P u) l) × True ok
          proof = Bool→Type× (all (good P u) l) ok (snd passes)

        includes : (w : fst (group W)) → T.∥ Σ[ v ∈ fst (group V) ] fst d (fst f v) ≡ fst g w ∥₁
        includes = source (λ w → T.∥ Σ[ v ∈ fst (group V) ] fst d (fst f v) ≡ fst g w ∥₁)
          (λ _ → T.squash₁)
          T.∣ C.0g , cong (fst d) (pres1 (snd f)) ∙ pres1 (snd d) ∙ sym (pres1 (snd g)) ∣₁
          (λ x y → T.rec2 T.squash₁ (λ { (v , e) (w , h) → T.∣ v C.+ w ,
            cong (fst d) (pres· (snd f) v w) ∙ pres· (snd d) (fst f v) (fst f w)
            ∙ cong₂ B._+_ e h ∙ sym (pres· (snd g) x y) ∣₁ }))
          (λ t h → T.∣ term V t , letter t h ∣₁)

    abstract
      descend : (x : fst (group X)) → isInIm g (fst d x) → isInIm f x
      descend x = T.rec T.squash₁ (λ { (w , h) → T.map
        (λ { (v , e) → v , isInjective→isMono d monic {x = fst f v} {y = x} (e ∙ h) }) (includes w) })
