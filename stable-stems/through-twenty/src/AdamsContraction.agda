{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsContraction where

-- A finite contracting homotopy on a strand of a Steenrod resolution.
-- The two outer groups may be arbitrary realizations. The first two
-- groups need basis extensions. Only the middle group needs
-- generation. No basis of the right-hand group is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; Bool→Type×; _and_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (_∷_; _++_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import BinaryFrames using (Two)
open import SteenrodChains
open import SteenrodBasisCoverage
open import BinaryChainEvaluation
open IsGroupHom

record Family (P : Profile) (u : ℕ) : Type₁ where
  constructor family
  field
    group : AbGroup ℓ-zero
    two : Two group
    term : Key → fst group
  module G = AbGroupStr (snd group)
  module Eval = Sum group
  read : Chain → fst group
  read = Eval.read term

  Generate : Type₁
  Generate = (Q : fst group → Type) → ((x : fst group) → isProp (Q x)) → Q G.0g →
    ((x y : fst group) → Q x → Q y → Q (x G.+ y)) →
    ((k : Key) → Basic P u k → Q (term k)) → (x : fst group) → Q x

  Extend : Type₁
  Extend = (W : AbGroup ℓ-zero) → Two W → (f : Key → fst W) →
    Σ[ g ∈ AbGroupHom group W ] ((t : Key) → Basic P u t → fst g (term t) ≡ f t)
open Family

module Maps {P Q : Profile} {u : ℕ} (X : Family P u) (Y : Family Q u) (r : Rows)
  (d : AbGroupHom (group X) (group Y)) where
  Realizes : Type
  Realizes = (t : Key) → Valid P u t → fst d (term X t) ≡ read Y (column r t)

  cycle : Realizes → (l : Chain) → True (all (good P u) l) →
    True (isEmpty (parity (apply (column r) l))) → isInKer d (read X l)
  cycle a l h p = columns d (term X) (term Y) (column r) (good P u)
    (λ t g → a t (valid P u t g)) l h
    ∙ Sum.Parity.cancel (group Y) (two Y) (term Y) (apply (column r) l) p

module Exact {A B C : Profile} {u : ℕ}
  (X : Family A u) (Y : Family B u) (Z : Family C u)
  (d e : Rows) (h k : Matrix)
  (f : AbGroupHom (group Y) (group X)) (g : AbGroupHom (group Z) (group Y))
  (a : Maps.Realizes Y X d f) (b : Maps.Realizes Z Y e g)
  (prev : Extend X) (mid : Generate Y) (next : Extend Y)
  (cert : (t : Key) → Basic B u t → True (Step.test A B C d e h k t)) where

  private
    module V = G Y
    module M = Step A B C d e h k
    first = prev (group Y) (two Y) (λ t → read Y (h t))
    second = next (group Z) (two Z) (λ t → read Z (k t))
    p = fst first
    q = fst second
    s = addGroupHom (group Y) (group Y) (compGroupHom f p) (compGroupHom q g)

    module At (t : Key) (v : Basic B u t) where
      y = column d t
      z = k t
      l = t ∷ (apply h y ++ apply (column e) z)
      split : (r : ℕ) → True (all (basis A r) y and
          (all (good C r) z and isEmpty (parity l))) →
        True (all (basis A r) y) × True (all (good C r) z) × True (isEmpty (parity l))
      split r c = fst m , Bool→Type× (all (good C r) z) (isEmpty (parity l)) (snd m)
        where m = Bool→Type× (all (basis A r) y) (all (good C r) z and isEmpty (parity l)) c

      tests = subst (λ r → True (all (basis A r) y) × True (all (good C r) z) × True (isEmpty (parity l)))
        (snd (fst v)) (split (weight B t) (cert t v))

      left : fst p (fst f (term Y t)) ≡ read Y (apply h y)
      left = cong (fst p) (a t (fst v))
        ∙ columns p (term X) (term Y) h (basis A u)
            (λ i w → snd first i (basic A u i w)) y (fst tests)

      right : fst g (fst q (term Y t)) ≡ read Y (apply (column e) z)
      right = cong (fst g) (snd second t v)
        ∙ columns g (term Z) (term Y) (column e) (good C u)
            (λ i w → b i (valid C u i w)) z (fst (snd tests))

      vanish : term Y t V.+ fst s (term Y t) ≡ V.0g
      vanish = cong (term Y t V.+_) (cong₂ V._+_ left right
          ∙ sym (Sum.append (group Y) (term Y) (apply h y) (apply (column e) z)))
        ∙ Sum.Parity.cancel (group Y) (two Y) (term Y) l (snd (snd tests))

    equality : (t : Key) → Basic B u t → fst s (term Y t) ≡ term Y t
    equality t v = let x = term Y t in sym (V.+IdL _)
      ∙ cong (V._+ fst s x) (sym (two Y x)) ∙ sym (V.+Assoc _ _ _)
      ∙ cong (x V.+_) (At.vanish t v) ∙ V.+IdR _

  splitting : (x : fst (group Y)) → fst p (fst f x) V.+ fst g (fst q x) ≡ x
  splitting = mid (λ x → fst s x ≡ x) (λ x → V.is-set _ _) (pres1 (snd s))
    (λ x y a b → pres· (snd s) x y ∙ cong₂ V._+_ a b) equality

  preimage : (x : fst (group Y)) → isInKer f x →
    Σ[ z ∈ fst (group Z) ] fst g z ≡ x
  preimage x r = fst q x , sym (V.+IdL _)
    ∙ cong (V._+ fst g (fst q x)) (sym (cong (fst p) r ∙ pres1 (snd p))) ∙ splitting x
