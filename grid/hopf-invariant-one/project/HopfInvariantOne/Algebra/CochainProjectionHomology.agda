{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CochainProjectionHomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.CochainProjectionComplex as Pc
import HopfInvariantOne.Algebra.CochainHomologyClasses as Class

module At (C : HC.ShortComplex ℓ-zero) (p : HC.ChainMap C C)
  (ii : ∀ x → HC.ChainMap.onIncoming p .fst (HC.ChainMap.onIncoming p .fst x) ≡ HC.ChainMap.onIncoming p .fst x)
  (im : ∀ x → HC.ChainMap.onMiddle p .fst (HC.ChainMap.onMiddle p .fst x) ≡ HC.ChainMap.onMiddle p .fst x)
  (io : ∀ x → HC.ChainMap.onOutgoing p .fst (HC.ChainMap.onOutgoing p .fst x) ≡ HC.ChainMap.onOutgoing p .fst x) where
  open Pc.At C p ii im io public
  module Full = HC.Construction C
  module Sub = HC.Construction sub
  module In = HC.Induced {source = sub} {target = C} include
  module Pr = HC.Induced {source = C} {target = sub} project
  module Act = HC.Induced {source = C} {target = C} p
  private
    module InL = Class.Map sub C include using (class-law)
    module PrL = Class.Map C sub project using (class-law)
    module ActL = Class.Map C C p using (class-law)
    on-full : ∀ h → In.onHomology (Pr.onHomology h) ≡ Act.onHomology h
    on-full = Class.At.agree C Full.Homology (λ h → In.onHomology (Pr.onHomology h)) Act.onHomology
      (λ v → cong In.onHomology (PrL.class-law v) ∙ InL.class-law (Pr.onCycles v)
        ∙ cong Full.class (Full.cycle≡ {x = In.onCycles (Pr.onCycles v)} {y = Act.onCycles v} refl) ∙ sym (ActL.class-law v))
    on-sub : ∀ z → Pr.onHomology (In.onHomology z) ≡ z
    on-sub = Class.At.agree sub Sub.Homology (λ z → Pr.onHomology (In.onHomology z)) (λ z → z)
      (λ v → cong Pr.onHomology (InL.class-law v) ∙ PrL.class-law (In.onCycles v)
        ∙ cong Sub.class (Sub.cycle≡ {x = Pr.onCycles (In.onCycles v)} {y = v} (M.same {u = Pr.onCycles (In.onCycles v) .fst} {v = v .fst} (v .fst .snd))))
  fixed-classes : Iso (Sub.Homology .fst) (Σ[ h ∈ Full.Homology .fst ] Act.onHomology h ≡ h)
  Iso.fun fixed-classes z = In.onHomology z , sym (on-full (In.onHomology z)) ∙ cong In.onHomology (on-sub z)
  Iso.inv fixed-classes (h , e) = Pr.onHomology h
  Iso.sec fixed-classes (h , e) = Σ≡Prop (λ _ → Full.Hg.is-set _ _) (on-full h ∙ e)
  Iso.ret fixed-classes = on-sub
