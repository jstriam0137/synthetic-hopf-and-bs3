{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.EqualStepLayerClass where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.ExactCouple.FiniteWindow as W

module At {ℓ : Level} (win : W.SecondaryWindow ℓ) where
  private
    module P = W.SecondaryWindow win
    module D = W.Construction win
    minus : {A B : AbGroup ℓ} (f : AbGroupHom A B) (x y : A .fst)
      → f .fst (AbGroupStr._-_ (A .snd) x y) ≡ AbGroupStr._-_ (B .snd) (f .fst x) (f .fst y)
    minus {A} {B} f x y = IsGroupHom.pres· (f .snd) x (AbGroupStr.-_ (A .snd) y)
      ∙ cong (AbGroupStr._+_ (B .snd) (f .fst x)) (IsGroupHom.presinv (f .snd) y)
  class-independent : (x y : P.C .fst) → P.step .fst x ≡ P.step .fst y
    → D.TH.class (D.layer-cycle x) ≡ D.TH.class (D.layer-cycle y)
  class-independent x y p = SQ.eq/ (D.layer-cycle x) (D.layer-cycle y)
    (PT.map (λ { (t , e) → t , D.TH.cycle≡ (sym (P.target-incoming t) ∙ cong (P.layer .fst) e ∙ minus {A = P.C} {B = D.T.Middle} P.layer x y) })
      (P.exact-step (x D.Cg.- y) (minus {A = P.C} {B = P.B} P.step x y
        ∙ cong (λ t → t D.Bg.- P.step .fst y) p ∙ D.Bg.+InvR (P.step .fst y))))
