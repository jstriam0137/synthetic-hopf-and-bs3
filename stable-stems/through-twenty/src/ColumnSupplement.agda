{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ColumnSupplement where

-- A change of generators may omit one direction. For spanning
-- arguments it suffices to add back that single letter.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; Bool→Type×; _and_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (_∷_; []; _++_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SteenrodChains
open import SteenrodBasisCoverage
open import BinaryChainEvaluation
open import AdamsContraction
open Family
open IsGroupHom

extra : Bool → Key → Chain
extra false t = []
extra true t = t ∷ []

ok : Profile → ℕ → Rows → Matrix → (Key → Bool) → Key → Key → Bool
ok P u r s include x t = all (good P u) (s t) and
  isEmpty (parity (t ∷ _++_ (extra (include t) x) (apply (column r) (s t))))

module At {P Q : Profile} {u : ℕ} (X : Family P u) (Y : Family Q u) (r : Rows)
  (d : AbGroupHom (group X) (group Y)) (action : Maps.Realizes X Y r d)
  (s : Matrix) (include : Key → Bool) (x : Key)
  (proof : (t : Key) → Basic Q u t → True (ok P u r s include x t))
  (generate : Generate Y) where
  private module B = G Y

  module Span (T : fst (group Y) → Type) (prop : (y : _) → isProp (T y))
    (base : T B.0g) (add : (y z : _) → T y → T z → T (y B.+ z))
    (hit : T (term Y x)) (image : (v : _) → T (fst d v)) where
    private
      abstract
        extra-hit : (b : Bool) → T (read Y (extra b x))
        extra-hit false = base
        extra-hit true = subst T (sym (B.+IdR _)) hit

        point : (t : Key) → Basic Q u t → T (term Y t)
        point t h = subst T equal (add _ _ (extra-hit (include t)) (image (read X (s t))))
          where
          l z : Chain
          l = extra (include t) x
          z = apply (column r) (s t)
          p : True (all (good P u) (s t)) × True (isEmpty (parity (t ∷ (l ++ z))))
          p = Bool→Type× (all (good P u) (s t)) _ (proof t h)
          van : term Y t B.+ (read Y l B.+ fst d (read X (s t))) ≡ B.0g
          van = cong (term Y t B.+_) (cong (read Y l B.+_)
                   (columns d (term X) (term Y) (column r) (good P u)
                     (λ i g → action i (valid P u i g)) (s t) (fst p))
                   ∙ sym (Sum.append (group Y) (term Y) l z))
            ∙ Sum.Parity.cancel (group Y) (two Y) (term Y) (t ∷ (l ++ z)) (snd p)
          equal : read Y l B.+ fst d (read X (s t)) ≡ term Y t
          equal = sym (B.+IdL _) ∙ cong (B._+ (read Y l B.+ fst d (read X (s t)))) (sym (two Y (term Y t)))
            ∙ sym (B.+Assoc _ _ _) ∙ cong (term Y t B.+_) van ∙ B.+IdR _

    all-elements : (y : fst (group Y)) → T y
    all-elements = generate T prop base add point
