{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteFreeLayerBarCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Bit
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Ext
import HopfInvariantOne.Geometry.FiniteGradedFreeLayer as Shift
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.ReducedModTwoExponent as Two

-- Coefficients are arbitrary homogeneous elements in the direct sum of
-- admissible operations. The inclusion lands in the actual cofiber row.
module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) (range : G.Cutoffs) (s : ℕ) where
    private
      module L = T.Layer layer using (L; degree; a; offset; module S)
      module R = Ext.Window.Row base w room layer range s using (Values; module By; module Y)
      module Y = R.Y using (Y; action)
    open EMCoordinates L.L using (count; degree)
    module At (j : Fin count) (e : ℕ) (b : L.offset j + e ≤ w) (values : R.Values) where
      private
        g = L.offset j
        t = g + e
        module F = R.By values t b using (extend; evaluates; module E)
        module B = Op.At.Sum e using (hom-agreement; basis)
        z = values j
        absolute : degree j + e ≡ L.a + t
        absolute = cong (_+ e) (sym (L.degree j)) ∙ sym (+-assoc L.a g e)
        axis : A.BasisWord e → F.E.Labels
        axis θ = j , θ .fst , θ .snd .fst , cong (degree j +_) (θ .snd .snd) ∙ absolute
        word : A.BasisWord e → F.E.H .fst
        word θ = F.E.actual (axis θ)
        module Transport (v : W.Word) (adm : W.Admissible v) where
          r = W.degree v
          compare : (d : ℕ) (eq : r ≡ d) (p : g + r ≡ g + d) →
            subst (λ u → Y.Y u .fst) p (Y.action g r (v , adm , refl) z) ≡ Y.action g d (v , adm , eq) z
          compare d eq = J (λ d eq → (p : g + r ≡ g + d) → subst (λ u → Y.Y u .fst) p (Y.action g r (v , adm , refl) z)
              ≡ Y.action g d (v , adm , eq) z)
            (λ p → cong (λ q → subst (λ u → Y.Y u .fst) q (Y.action g r (v , adm , refl) z)) (isSetℕ _ _ p refl)
             ∙ substRefl (Y.action g r (v , adm , refl) z)) eq
      inclusion : AbGroupHom (Op.At.Free e) F.E.H
      inclusion = UP.⊕HIT→H-hom (A.BasisWord e) (λ _ → Scalars .fst) (λ _ → Scalars .snd) F.E.H
        (λ θ → Bit.Line.hom F.E.H (Two.doubles (L.a + t) (cofib∙ (L.S.projection .fst))) (word θ))
      on-axis : (θ : A.BasisWord e) → inclusion .fst (B.basis θ .fst true) ≡ word θ
      on-axis θ = refl
      module Into (coefficient : AbGroupHom (Op.At.Free e) (Y.Y t))
        (basis : (θ : A.BasisWord e) → coefficient .fst (B.basis θ .fst true) ≡ Y.action g e θ z) where
        private
          lhs = compGroupHom inclusion F.extend
          agree : (θ : A.BasisWord e) (u : Scalars .fst) → lhs .fst (B.basis θ .fst u) ≡ coefficient .fst (B.basis θ .fst u)
          agree θ false = IsGroupHom.pres1 (compGroupHom (B.basis θ) lhs .snd)
            ∙ sym (IsGroupHom.pres1 (compGroupHom (B.basis θ) coefficient .snd))
          agree θ true = F.evaluates (axis θ)
            ∙ Transport.compare (θ .fst) (θ .snd .fst) e (θ .snd .snd)
                (Shift.Shift.lower L.a g (degree j) t (L.degree j) (axis θ .snd) .snd .snd)
            ∙ sym (basis θ)
        all-operations : (c : Op.At.Free e .fst) → F.extend .fst (inclusion .fst c) ≡ coefficient .fst c
        all-operations = B.hom-agreement (Y.Y t) lhs coefficient agree
