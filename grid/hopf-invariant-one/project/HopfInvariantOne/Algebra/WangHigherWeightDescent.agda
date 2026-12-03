{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangHigherWeightDescent where

-- Vanishing of the leading May E₂ class lowers a genuine normalized
-- cobar cocycle by one filtration while preserving its actual class.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangCobarFilteredCycles as Layers
import HopfInvariantOne.Algebra.MayDegreeFiltrationBound as Bound
import HopfInvariantOne.Algebra.MayLeadingCycles as Leading
import HopfInvariantOne.Algebra.MayBigradedSecondPage as Page
import HopfInvariantOne.Algebra.MilnorBigraded as BG

module At (d : ℕ) where
  open Layers.InDegree d
  private
    subtract-exact : (x : H.Cycles .fst) (b : BG.N d 2 .fst)
      → H.class (x H.Zg.- H.boundaryHom .fst b) ≡ H.class x
    subtract-exact x b = IsGroupHom.pres· (H.classHom .snd) x (H.Zg.- H.boundaryHom .fst b)
      ∙ cong (H.Hg._+_ (H.class x)) (IsGroupHom.presinv (H.classHom .snd) (H.boundaryHom .fst b)
        ∙ cong H.Hg.-_ (H.image→class-zero (H.boundaryHom .fst b) PT.∣ b , refl ∣₁)
        ∙ GroupTheory.inv1g (AbGroup→Group H.Homology)) ∙ H.Hg.+IdR _

  module Reduce (p : ℕ) (x : K.Cycles (2 + p) .fst) where
    private
      t = suc p
      k = suc t
      module Q = Page.InDegree.Page d t 1
      module M = Leading.Construction.From d p 1 (x .fst) (AbGroupStr.0g (F.Filtered p 4 .snd)) (cong fst (x .snd))
      module Z = AbGroupStr (BG.N d 3 .snd)

    leading-class = Q.class M.second
    lower : leading-class ≡ Q.Hg.0g → PT.∥ Σ[ y ∈ K.Cycles t .fst ] actual k .fst x ≡ actual t .fst y ∥₁
    lower zero = PT.map (λ { (a , b , y , corr) → choose (a .fst) (b .fst) y corr }) (M.cancel zero)
      where
      choose : (a b : BG.N d 2 .fst) (y : F.Filtered t 3 .fst)
        → y .fst ≡ (x .fst .fst Z.- BG.d d 2 .fst a) Z.- BG.d d 2 .fst b
        → Σ[ z ∈ K.Cycles t .fst ] actual k .fst x ≡ actual t .fst z
      choose a b y corr = z , sym (cong H.class (H.cycle≡ {x = actualCycle t .fst z} {y = corrected} corr) ∙ subtract-exact rest b ∙ subtract-exact original a)
        where
        original = actualCycle k .fst x
        rest = original H.Zg.- H.boundaryHom .fst a
        corrected = rest H.Zg.- H.boundaryHom .fst b
        z : K.Cycles t .fst
        z = y , kerGroup≡ (F.discard t 4) (cong (BG.d d 3 .fst) corr ∙ corrected .snd)

  at-cutoff : (z : H.Cycles .fst) → Σ[ x ∈ K.Cycles d .fst ] actual d .fst x ≡ H.class z
  at-cutoff z = x , cong H.class (H.cycle≡ {x = actualCycle d .fst x} {y = z} refl)
    where
    x : K.Cycles d .fst
    x = Bound.InDegree.entire d d ≤-refl 3 .fst (z .fst) , kerGroup≡ (F.discard d 4) (z .snd)
