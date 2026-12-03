{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedFreeBarWordExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc)
open import Cubical.Data.Bool using (true)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Bit
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Graded
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.ReducedModTwoExponent as F₂

-- Values on unit-leading homogeneous generators through w. On a positive
-- leading word theta | z, apply the actual operation theta to the value of z.
module At (range : Graded.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (X : Pointed₀) where
  private module Fg (r : ℕ) = Bar.In range r using (B; free-leading; unit-leading; positive-leading)
  H : ℕ → AbGroup ℓ-zero
  H r = coHomRedGr (suc (k + r)) ℤ/2 X
  Values = (r : ℕ) → r ≤ w → AbGroupHom (Fg.B r s) (H r)
  module In (values : Values) (r : ℕ) (bound : r ≤ w) where
    private module B = Graded.In.At range (suc s) r using (module P; module Sum; lists; Bar)
    module Cell (q : B.P.Profile) where
      e = suc (q .fst F.zero)
      tail-slots : F.Fin s → ℕ
      tail-slots = λ i → q .fst (F.suc i)
      t = Weight.sumFin s (λ i → suc (tail-slots i))
      private
        module T = Graded.In.At range s t using (module P; module Sum; lists)
      tail-profile : T.P.Profile
      tail-profile = tail-slots , refl
      private
        fits : t ≤ w
        fits = ≤-trans (subst (t ≤_) (q .snd) ≤SumRight) bound
        stable : e < suc (k + t)
        stable = suc-≤-suc (≤-trans (subst (e ≤_) (q .snd) ≤SumLeft) (≤-trans bound (≤-trans ample ≤SumLeft)))
        shifts : (k + t) + e ≡ k + r
        shifts = sym (+-assoc k t e) ∙ cong (k +_) (+-comm t e ∙ q .snd)
      label = Words.Labels (B.lists q)
      generator : label → H r .fst
      generator (a , z) = subst (λ u → coHomRed (suc u) ℤ/2 X) shifts
        (Act.At.On.action (k + t) e stable (Op.At.Sum.basis e a .fst true) X .fst
          (values t fits .fst (T.Sum.basis tail-profile .fst (Words.axis (T.lists tail-profile) z))))
      private
        module S = Words.FreeWords (B.lists q)
        extend = UP.⊕HIT→H-hom label S.Carrier S.structure (H r)
          (λ z → Bit.Line.hom (H r) (F₂.doubles (suc (k + r)) X) (generator z))
      column = compGroupHom (GroupEquiv→GroupHom (Words.chart (B.lists q))) extend
      on-axis : (z : label) → column .fst (Words.axis (B.lists q) z) ≡ generator z
      on-axis z = cong (extend .fst) (Words.computes (B.lists q) z)
    positive : AbGroupHom B.Bar (H r)
    positive = UP.⊕HIT→H-hom B.P.Profile B.Sum.Carrier B.Sum.structure (H r) Cell.column
    private
      module G = AbGroupStr (H r .snd)
      module Split (A B : AbGroup ℓ-zero) (u : AbGroupHom A (H r)) (v : AbGroupHom B (H r)) where
        left : AbGroupHom (dirProdAb A B) A
        left = fst , makeIsGroupHom λ _ _ → refl
        right : AbGroupHom (dirProdAb A B) B
        right = snd , makeIsGroupHom λ _ _ → refl
        hom : AbGroupHom (dirProdAb A B) (H r)
        hom = addGroupHom (dirProdAb A B) (H r) (compGroupHom left u) (compGroupHom right v)
    extension : AbGroupHom (Fg.free-leading r s) (H r)
    extension = Split.hom (Fg.B r s) B.Bar (values r bound) positive
    on-unit : ∀ z → extension .fst (Fg.unit-leading r s .fst z) ≡ values r bound .fst z
    on-unit z = cong (G._+_ (values r bound .fst z)) (IsGroupHom.pres1 (positive .snd)) ∙ G.+IdR _
    on-positive-word : (q : B.P.Profile) (z : Cell.label q) →
      extension .fst (Fg.positive-leading r s .fst (B.Sum.basis q .fst (Words.axis (B.lists q) z))) ≡ Cell.generator q z
    on-positive-word q z = cong (λ x → x G.+ y) (IsGroupHom.pres1 ((values r bound) .snd)) ∙ G.+IdL y ∙ Cell.on-axis q z
      where y = positive .fst (B.Sum.basis q .fst (Words.axis (B.lists q) z))
