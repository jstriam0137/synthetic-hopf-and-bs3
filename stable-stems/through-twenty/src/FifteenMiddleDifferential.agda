{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenMiddleDifferential where

-- H₉ descends along E² to a nonzero binary invariant on S¹¹.
-- Its kernel is the image of S⁷, including the ηκ class.

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import JamesDifferential

private module ParityDescent where
  -- Descend a parity map through a quotient, keeping its image and
  -- reading its kernel on any smaller summand with the same image.
  open import Cubical.Foundations.Prelude
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import ThreeByThree using (Period)

  module Along {A B C D Z : Group₀}
    (i : GroupHom A B) (E : GroupHom B C) (q : GroupHom C D) (onto : isSurjective q)
    (back : GroupHom B A) (reduce : (x : fst B) → fst q (fst E x) ≡ fst q (fst E (fst i (fst back x))))
    (H : GroupHom C Z) (ignore : (v : fst C) → isInKer q v → isInKer H v)
    (restrict : (x : fst B) → isInKer H (fst E x))
    (converse : (v : fst C) → isInKer H v → isInIm E v)
    (bounded : (v : fst C) → Period 2 Z (fst H v))
    (nonzero : ¬ ((v : fst C) → isInKer H v)) where
    private
      module V = JamesDifferential.Along.Onto q H ignore onto
      module Y = GroupStr (snd Z)
      rise = compGroupHom i (compGroupHom E q)
    abstract
      d : GroupHom D Z
      d = V.hom

      bit : (x : fst D) → Period 2 Z (fst d x)
      bit x = T.rec (Y.is-set _ _) (λ { (v , z) → cong (pos 2 ℤ[ Z ]·_)
        (cong (fst d) (sym z) ∙ V.triangle v) ∙ bounded v }) (onto x)

      nz : ¬ ((x : fst D) → isInKer d x)
      nz h = nonzero λ x → sym (V.triangle x) ∙ h (fst q x)

      annihilate : (x : fst A) → isInKer d (fst rise x)
      annihilate x = V.triangle (fst E (fst i x)) ∙ restrict (fst i x)

      high : (x : fst D) → isInKer d x → isInIm rise x
      high x z = T.rec T.squash₁ (λ { (v , r) → T.map
        (λ { (w , u) → fst back w , sym (reduce w) ∙ cong (fst q) u ∙ r })
        (converse v (sym (V.triangle v) ∙ cong (fst d) r ∙ z)) }) (onto x)

open import Cubical.Foundations.Prelude hiding (lift)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import SuspensionComposition using (module Post)
open import ThreeByThree using (send; Period)
open import LowProducts using (η)
open import FifteenNineDescent hiding (module V)
open import FifteenSevenLower using (A; B₇; two; t; back)
open import FifteenOctonionCoordinates using (E₇; double; put; put₉; D; decompose; trace)
open import FifteenSigmaColumn using (up; killed)
open import EightLetterBoundary renaming (E to E₈) using ()
open import EightLetterPassage using (James; Agreement)
open import EighthSuspension using (Z)
import FifteenMiddleKernel
import FifteenOctonionCoordinates as O
import EightLetterIndex

import FourteenthDescent as Descent
import FifteenEta as Eta
import FourteenBinary as Mark
open IsGroupHom

rise = compGroupHom double q
private
  module X = GroupStr (snd B₁₁)
  module Y = GroupStr (snd Z)

module At (live : Live) (injective : isInjective up) where
  module K = FifteenMiddleKernel.At injective

  abstract
    binary : (x : fst B₉) → isInKer q x → Period 2 B₉ x
    binary x p = T.rec (S.squash₂ _ _) (λ { (v , t) →
      subst (Period 2 B₉) t (send {n = 2} put₉ v (two v)) }) (K.exact x p)

    off : (x : fst A) → isInKer rise (fst D x)
    off x = cong (fst q) (O.killed x) ∙ pres1 (snd q)

    low : (x : fst B₇) → isInKer rise x → isInIm D x
    low x p = O.exact x (T.rec (S.squash₂ _ _) (λ { (a , z) →
      sym z ∙ cong (fst put₉) (sym (O.section a) ∙ sym (L.computes (fst put₉ a) T.∣ fst put a , refl ∣₁ (fst put a) refl) ∙ L.computes (fst put₉ a) T.∣ fst put a , refl ∣₁ (fst E₇ x) (sym z)
        ∙ O.forget x) ∙ pres1 (snd put₉) }) (K.exact (fst double x) p))
      where
      module L = JamesDifferential.Along E₈ trace O.invisible

    reduce : (x : fst EightLetterBoundary.A) → fst t x ≡ fst rise (fst back x)
    reduce x = cong (fst t) (decompose x) ∙ pres· (snd t) (fst put (fst trace x)) (fst E₇ (fst back x))
      ∙ cong (X._· fst rise (fst back x)) (killed injective (fst trace x)) ∙ X.·IdL _

    lift : isInIm (compGroupHom rise up) Eta.ηκ
    lift = T.map (λ { (v , z) → let b = fst (π'∘∙Hom 22 (η 5)) v
      in fst back b , cong (fst up) (sym (reduce b)) ∙ Post.natural 22 8 7 (η 5) 9 v
      ∙ cong (fst Eta.product) z ∙ Mark.eta }) (Descent.onto Mark.κ)

  module Along (H : GroupHom B₉ Z)
    (restrict : (x : fst EightLetterBoundary.A) → isInKer H (fst E₈ x))
    (converse : (v : fst B₉) → isInKer H v → isInIm E₈ v)
    (bounded : (v : fst B₉) → Period 2 Z (fst H v))
    (nonzero : ¬ ((v : fst B₉) → isInKer H v)) where
    private
      abstract
        ignore : (x : fst B₉) → isInKer q x → isInKer H x
        ignore x p = T.rec (Y.is-set _ _) (λ { (v , r) → cong (fst H) (sym r) ∙ restrict (fst put v) })
          (K.exact x p)
    open ParityDescent.Along E₇ E₈ q (onto live) back reduce H ignore restrict converse bounded nonzero public
    abstract
      short : (x : fst B₁₁) → fst up x ≡ Eta.ηκ → isInKer d x
      short x t = T.rec (Y.is-set _ _) (λ { (v , z) → cong (fst d)
        (isInjective→isMono up injective {x} {fst rise v} (t ∙ sym z)) ∙ annihilate v }) lift

  module With (h : James) (p : Agreement h) where
    module J = EightLetterIndex.At h p
    open Along J.H J.annihilate J.exact J.period J.nonzero public
