{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Comparison.HomotopicPageMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡)
import Cubical.HITs.SetQuotients as SQ
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as H

-- The relative cutoff maps and the two maps to a tensor resolution each
-- compare parallel arrows, so the source and target complexes can differ.
module At {C D : H.ShortComplex ℓ-zero} (f g : H.ChainMap C D) where
  private
    module A = H.ShortComplex C
    module B = H.ShortComplex D
    module S = H.Construction C
    module T = H.Construction D
    module F = H.Induced f
    module G = H.Induced g
    module M = AbGroupStr (B.Middle .snd)
    a = H.ChainMap.onMiddle f
    b = H.ChainMap.onMiddle g
  module From (two : (x : B.Middle .fst) → x M.+ x ≡ M.0g)
    (back : AbGroupHom A.Middle B.Incoming) (next : AbGroupHom A.Outgoing B.Middle)
    (homotopy : (x : A.Middle .fst) → B.incoming .fst (back .fst x) M.+ next .fst (A.outgoing .fst x) ≡ a .fst x M.+ b .fst x) where
    private
      negative : (x : B.Middle .fst) → M.- x ≡ x
      negative x = sym (M.+IdL (M.- x)) ∙ cong (M._+ (M.- x)) (sym (two x)) ∙ sym (M.+Assoc x x (M.- x))
        ∙ cong (M._+_ x) (M.+InvR x) ∙ M.+IdR x
      on-cycle : (z : S.Cycles .fst) → B.incoming .fst (back .fst (z .fst)) ≡ a .fst (z .fst) M.- b .fst (z .fst)
      on-cycle (x , closed) = sym (M.+IdR _) ∙ cong (M._+_ _) (sym (cong (next .fst) closed ∙ IsGroupHom.pres1 (next .snd)))
        ∙ homotopy x ∙ cong (M._+_ (a .fst x)) (sym (negative (b .fst x)))
    abstract
      same : (z : S.Homology .fst) → F.onHomology z ≡ G.onHomology z
      same = SQ.elimProp (λ _ → T.Hg.is-set _ _) λ z → SQ.eq/ (F.onCycles z) (G.onCycles z)
        PT.∣ back .fst (z .fst) , T.cycle≡ (on-cycle z) ∣₁
      equality : F.onHomologyHom ≡ G.onHomologyHom
      equality = GroupHom≡ (funExt same)
