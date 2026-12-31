{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSixHalf where

-- The unique involution in the eleventh stem factors through
-- η₁₁. Consequently every eleven-class on S⁶ kills that involution.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import LowProducts using (η)
open import SuspensionComposition using (iterate; module Post)
open import ThreeByThree using (Period)
open import SixteenSixExact using (A₆; Y)
open import SixteenSixDouble using (module Section)
open import ElevenStability using (eleven)
import ElevenCoordinates as C
import ElevenComplete as Z
import MuClassification as M
import EtaTwoStable as E
open S using (∣_∣₂)
open IsGroupHom

import CyclicImageExponent as Bound
open import Cubical.Foundations.Equiv using (retEq)

private
  module At (w : S₊∙ 11 →∙ S₊∙ 6) where
    open Section w
    h = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv eleven)) s

    abstract
      factor : (x : π' 22 (S₊∙ 12)) → ∣ w ∘∙ η 8 ∣₂ ≡ 1π' 12 →
        isInKer s (fst (π'∘∙Hom 21 (η 8)) x)
      factor = S.elim (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → S.squash₂ _ _))
        λ g t → cong ∣_∣₂ (sym (∘∙-assoc w (η 8) g)) ∙ cong (S.map (_∘∙ g)) t
          ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

    module With (d : Z.Candidate) (u : Z.Root) (c : M.Candidate) where
      module V = E.At c
      e = Z.chart d u
      module Q = Bound.At (π'-comm 22 {A = S₊∙ 13}) 503 e h 252
      up = iterate 13 2 8
      abstract
        vanishes : isInKer h (fst (fst e) (252 , tt))
        vanishes = cong (fst h) (C.At.half d u ∙ sym V.marked)
          ∙ cong (fst s) (retEq (fst eleven) (fst up V.z)
            ∙ Post.natural 12 2 1 HopfMap 9 V.W.y)
          ∙ factor (fst (iterate 12 2 9) V.W.y) kill-η

        all : (y : fst Y) → Period 252 A₆ (fst s y)
        all y = cong (pos 252 ℤ[ A₆ ]·_) (cong (fst s) (sym (retEq (fst eleven) y)))
          ∙ Q.bound vanishes (fst (fst eleven) y)

abstract
  half : (w : S₊∙ 11 →∙ S₊∙ 6) (y : fst Y) → Period 252 A₆ (fst (Section.s w) y)
  half w y = T.rec2 (S.squash₂ _ _) (λ d u → T.rec (S.squash₂ _ _)
    (λ c → At.With.all w d u c y) M.exists) Z.exists Z.roots
