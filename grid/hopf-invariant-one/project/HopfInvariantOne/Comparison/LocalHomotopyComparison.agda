{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Comparison.LocalHomotopyComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.SetQuotients as SQ
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as H

-- Only the two adjacent components of each chain homotopy enter E₂.
module Law (C : H.ShortComplex ℓ-zero) where
  open H.ShortComplex C
  private module M = AbGroupStr (Middle .snd)
  record Contraction (v : Middle .fst → Middle .fst) : Type₀ where
    field
      back : AbGroupHom Middle Incoming
      next : AbGroupHom Outgoing Middle
      square : (x : Middle .fst) → incoming .fst (back .fst x) M.+ next .fst (outgoing .fst x) ≡ v x M.+ x
  module By (two : (x : Middle .fst) → x M.+ x ≡ M.0g) where
    private
      inverse-self : (x : Middle .fst) → M.- x ≡ x
      inverse-self x = sym (M.+IdL (M.- x)) ∙ cong (M._+ (M.- x)) (sym (two x)) ∙ sym (M.+Assoc x x (M.- x))
        ∙ cong (M._+_ x) (M.+InvR x) ∙ M.+IdR x
    module At (v : Middle .fst → Middle .fst) (s : Contraction v) where
      open Contraction s
      on-cycle : (z : H.Construction.Cycles C .fst) → incoming .fst (back .fst (z .fst)) ≡ v (z .fst) M.- z .fst
      on-cycle (x , closed) = sym (M.+IdR _) ∙ cong (M._+_ _) (sym (cong (next .fst) closed ∙ IsGroupHom.pres1 (next .snd)))
        ∙ square x ∙ cong (M._+_ (v x)) (sym (inverse-self x))

module At {C D : H.ShortComplex ℓ-zero} (f : H.ChainMap C D) (g : H.ChainMap D C) where
  private
    module F = H.Induced f using (onHomology; onHomologyHom; onCycles)
    module G = H.Induced g using (onHomology; onHomologyHom; onCycles)
    module S = H.Construction C using (module Mg; module Hg; class; cycle≡)
    module T = H.Construction D using (module Mg; module Hg; class; cycle≡)
  gf : H.ShortComplex.Middle C .fst → H.ShortComplex.Middle C .fst
  gf = λ x → (H.ChainMap.onMiddle g) .fst ((H.ChainMap.onMiddle f) .fst x)
  fg : H.ShortComplex.Middle D .fst → H.ShortComplex.Middle D .fst
  fg = λ y → (H.ChainMap.onMiddle f) .fst ((H.ChainMap.onMiddle g) .fst y)
  module From (tc : (x : H.ShortComplex.Middle C .fst) → x S.Mg.+ x ≡ S.Mg.0g) (td : (y : H.ShortComplex.Middle D .fst) → y T.Mg.+ y ≡ T.Mg.0g)
    (left : Law.Contraction C gf) (right : Law.Contraction D fg) where
    private
      module L = Law.By.At C tc gf left using (on-cycle)
      module R = Law.By.At D td fg right using (on-cycle)
      ret : (x : H.Construction.Homology C .fst) → G.onHomology (F.onHomology x) ≡ x
      ret = SQ.elimProp (λ _ → S.Hg.is-set _ _) (λ z → SQ.eq/ (G.onCycles (F.onCycles z)) z
        PT.∣ Law.Contraction.back left .fst (z .fst) , S.cycle≡ (L.on-cycle z) ∣₁)
      sec : (y : H.Construction.Homology D .fst) → F.onHomology (G.onHomology y) ≡ y
      sec = SQ.elimProp (λ _ → T.Hg.is-set _ _) (λ z → SQ.eq/ (F.onCycles (G.onCycles z)) z
        PT.∣ Law.Contraction.back right .fst (z .fst) , T.cycle≡ (R.on-cycle z) ∣₁)
    equivalence : AbGroupEquiv (H.Construction.Homology C) (H.Construction.Homology D)
    equivalence .fst = isoToEquiv (iso F.onHomology G.onHomology sec ret)
    equivalence .snd = F.onHomologyHom .snd
