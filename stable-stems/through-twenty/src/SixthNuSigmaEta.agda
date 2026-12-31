{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthNuSigmaEta where

-- The stable kernel of π₁₇(S⁶) is cyclic of order four.
-- Its only possible nonzero involution is W₆ν₁₁².

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms

private module CyclicKernelInvolution where
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
  open import Cubical.Data.Fin.Properties using (discreteFin)
  open import Cubical.Relation.Nullary using (EquivPresDiscrete; ¬_; yes; no)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
  open import ThreeByThree using (Period)
  import CyclicInvolutionMatch

  module At {A B : Group₀} (f : GroupHom A B) (n : ℕ) (e : GroupEquiv (ℤGroup/ suc n) (kerGroup f))
      (m : ℕ) (s : 2 · m ≡ suc n) (u : fst A) (p : isInKer f u) (t : Period 2 A u)
      (h : ¬ (u ≡ GroupStr.1g (snd A))) where
    private
      K = kerGroup f
      z = GroupStr.1g (snd K)
      module M = CyclicInvolutionMatch.At n e m s

    abstract
      classify : (x : fst A) → isInKer f x → Period 2 A x → (x ≡ fst z) ⊎ (x ≡ u)
      classify x q a with EquivPresDiscrete (fst e) discreteFin (x , q) z
      ... | yes b = inl (cong fst b)
      ... | no b = inr (cong fst (M.unique (x , q) (u , p) (kerGroup≡ f a) (kerGroup≡ f t)
        b (λ r → h (cong fst r))))

open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.ClassicalLow using (first)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import LowProducts using (ν)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import EleventhDescent using (B; E₅)
open import SixthCriterion public using (wν²)
open import SixthSplitting using (up)
open import SuspensionComposition using (iterate; raise; module Post)
import SixthChoice
import SixthNonzero

import CyclicComposition
import NullHopf
import MarkedNullHopf
open ST using (∣_∣₂)
open IsGroupHom

Cases : fst B → Type₀
Cases x = (x ≡ 1π' 17) ⊎ (x ≡ wν²)

private
  module P = CyclicComposition.At 7 6 (S₊∙ 12) 22 238
    (third-stem 7) (seventh-stem 6) (ν 7) (σ 6)
    (third-stem-at-one 7) (seventh-stem-at-one 6)
  abstract
    dies : isInKer up wν²
    dies = cong (fst (iterate 17 6 6)) SixthCriterion.killed ∙ pres1 (snd (iterate 17 6 6))

    two : Period 2 B wν²
    two = subst (Period 2 B) SixthNonzero.marked (send {n = 2} E₅ SixthNonzero.lift SixthNonzero.order)

    stable : (f : S₊∙ 9 →∙ S₊∙ 6) (g : S₊∙ 16 →∙ S₊∙ 9) →
      isInKer (iterate 15 5 6) ∣ f ∘∙ g ∣₂
    stable f g = Post.natural 15 8 5 f 6 ∣ g ∣₂
      ∙ P.vanishes (NullHopf.other-order MarkedNullHopf.full) (raise 8 5 6 f) (raise 15 8 6 g)

abstract
  classify : (x : fst B) → isInKer up x → Period 2 B x → Cases x
  classify = CyclicKernelInvolution.At.classify up 3 SixthChoice.Split.kernel 2 refl wν² dies two SixthNonzero.nonzero

  products : (f : S₊∙ 9 →∙ S₊∙ 6) (g : S₊∙ 16 →∙ S₊∙ 9) (x : π' 17 (S₊∙ 16)) →
    Cases (fst (π'∘∙Hom 16 (f ∘∙ g)) x)
  products f g x = classify _ (Post.natural 16 15 5 (f ∘∙ g) 7 x ∙ later (fst (iterate 16 15 7) x))
    (send {n = 2} (π'∘∙Hom 16 (f ∘∙ g)) x (Chart.period 1 _ (first 13) x))
    where
    later : (v : π' 24 (S₊∙ 23)) → isInKer (π'∘∙Hom 23 (raise 15 5 7 (f ∘∙ g))) v
    later = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (ST.map (_∘∙ u)) (cong (fst (iterate 21 11 1)) (stable f g) ∙ pres1 (snd (iterate 21 11 1)))
        ∙ cong ∣_∣₂ (constantPointed≡ _ refl)
