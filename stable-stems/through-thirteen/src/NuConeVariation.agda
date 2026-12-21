{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuConeVariation where

-- The two sources of ambiguity are independent. In dimension twenty
-- the bottom restriction is determined by its projection. In dimension
-- twenty-one the ambiguity has exponent four, while the top coordinate
-- of every test class is divisible by eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import SuspendedClasses using (up∙; normalize; compose-class)
open import SuspensionComposition using (raise)
open import HigherStems.ScalarComposition using (pinchMultiple-class)
open import HigherStems.HopfPrimary using (σ₂)
open import NinthStemCandidate using (left; middle; right)
open import MooreEta using (M; H; module C; mark; alternatives)
open import NuConeLift using (suspend; on-map; Choice; map; project)
open import ThirteenCells using (q; Cν)
import StemSeven.EtaPre as Pre
import SuspendedEvaluation
import NuConeLow
open ST using (∣_∣₂)
open IsGroupHom

private
  i = C.Middle.quotient
  e = suspend (S₊∙ 13) 19 8
  σ = σ₂ 2
  σ₉ = raise 17 10 9 σ
  σ₁₀ = raise 17 10 10 σ
  G = π'Gr 27 (S₊∙ 21)

  opaque
    multiple : fst e mark ≡ pos 8 ℤ[ G ]· ∣ σ₁₀ ∣₂
    multiple = cong (fst e) (cong ∣_∣₂ (normalize 18 right))
      ∙ cong (fst (suspend (S₊∙ 11) 17 10)) (sym (pinchMultiple-class 17 8 σ))
      ∙ homPresℤ· (suspend (S₊∙ 11) 17 10) ∣ σ ∣₂ (pos 8)

    restriction : (c : Choice) →
      ∣ q ∘∙ (map c ∘∙ up∙ 8 i) ∣₂ ≡ ∣ up∙ 8 left ∣₂
    restriction c = cong ∣_∣₂ (sym (∘∙-assoc q (map c) (up∙ 8 i)) ∙ cong (_∘∙ up∙ 8 i) (project c))
      ∙ sym (compose-class 8 (C.extension (fst c)) i)
      ∙ cong (λ u → ∣ up∙ 8 u ∣₂) (C.extension-restrict (fst c))

    same-bottom : (c d : Choice) → ∣ map c ∘∙ up∙ 8 i ∣₂ ≡ ∣ map d ∘∙ up∙ 8 i ∣₂
    same-bottom c d = NuConeLow.mono {x = ∣ map c ∘∙ up∙ 8 i ∣₂} {y = ∣ map d ∘∙ up∙ 8 i ∣₂}
      (restriction c ∙ sym (restriction d))

module Variation (Y : Pointed₀) (small : (x : fst (π'Gr 20 Y)) → Period 4 (π'Gr 20 Y) x) where
  private
    pre = Pre.With.At.by σ₉ Y
    U = π'Gr 20 Y
    V = π'Gr 27 Y

    opaque
      annihilate : (u : S₊∙ 21 →∙ Y) → fst (π'∘∙Hom 27 u) (fst e mark) ≡ 1π' 28
      annihilate u = cong (fst (π'∘∙Hom 27 u)) multiple
        ∙ homPresℤ· (π'∘∙Hom 27 u) ∣ σ₁₀ ∣₂ (pos 8)
        ∙ sym (homPresℤ· pre ∣ u ∣₂ (pos 8))
        ∙ cong (fst pre) (multiply U ∣ u ∣₂ 2 4 ∙ cong (pos 2 ℤ[ U ]·_) (small ∣ u ∣₂)
          ∙ rUnitℤ· U (pos 2)) ∙ pres1 (snd pre)

      evaluate : (u : S₊∙ 21 →∙ Y) (x : fst H) →
        fst (π'∘∙Hom 27 u) (fst e (fst MooreEta.top x)) ≡ 1π' 28
      evaluate u x = Sum.rec
        (λ p → cong (fst (π'∘∙Hom 27 u)) (cong (fst e) p ∙ pres1 (snd e)) ∙ pres1 (snd (π'∘∙Hom 27 u)))
        (λ p → cong (fst (π'∘∙Hom 27 u)) (cong (fst e) p) ∙ annihilate u)
        (alternatives x)

  module Test (z : S₊∙ 20 →∙ M) where
    private
      action : fst U → fst V
      action = ST.map (_∘∙ up∙ 8 z) ∘ ST.map (_∘∙ up∙ 8 C.collapse)

      opaque
        zero : (x : fst U) → action x ≡ 1π' 28
        zero = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (∘∙-assoc u (up∙ 8 C.collapse) (up∙ 8 z))
          ∙ cong (fst (π'∘∙Hom 27 u)) (sym (compose-class 8 C.collapse z)
            ∙ sym (on-map 19 8 (C.collapse ∘∙ z))) ∙ evaluate u ∣ z ∣₂

    module Compare = SuspendedEvaluation.At.Test {Z = S₊∙ 20} middle Y z (λ a b → zero a ∙ sym (zero b))

private module Target = Variation Cν NuConeLow.four

opaque
  same : (c d : Choice) (z : S₊∙ 20 →∙ M) →
    ∣ map c ∘∙ up∙ 8 z ∣₂ ≡ ∣ map d ∘∙ up∙ 8 z ∣₂
  same c d z = Target.Test.Compare.same z ∣ map c ∣₂ ∣ map d ∣₂ (same-bottom c d)
