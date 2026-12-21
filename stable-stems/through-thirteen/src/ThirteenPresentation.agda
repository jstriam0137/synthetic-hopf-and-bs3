{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenPresentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer; isSurjective; isInjective; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableSecond using (second-stem; second-stem-at-one)
open IsGroupHom
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import LowProducts using (ν)
open import ThirteenJames
open import ThirteenKernel using (rise; from-nine; kernel; onto; two; four)
open import ThirteenColumns using (module W₁₁; module D₁₁) renaming (zero to invisible)
open import ThirteenDescent using (nine-mono; ten-mono) renaming (nine to nine-onto)
open import StemThree.CyclicPower using (module Generated)
import StemSeven.TorsionTransfer as Transfer
import CyclicKernel

-- The only possible relation in the stable quotient of π₂₂(S⁹) is
-- the double desuspension of W₁₁ν₂₁. Its vanishing is left open.
up = iterate 21 8 2
private
  module C = CyclicKernel.Column 23 (third-stem 16) D₁₁.attaching E₁₁
    (D₁₁.exact (7 , refl) (6 , refl))
  module X = GroupStr (snd A₉)
  module Y = GroupStr (snd A₁₁)
  abstract
    injective : isInjective up
    injective x t = nine-mono _ (ten-mono _ t)

    mono : isMono up
    mono = isInjective→isMono up injective

    lift-class : Σ[ x ∈ fst A₉ ] fst up x ≡ C.u
    lift-class = T.rec (λ u v → Σ≡Prop (λ _ → Y.is-set _ _)
      (mono {fst u} {fst v} (snd u ∙ sym (snd v)))) (λ w → w)
      (T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (x , q) → x , cong (fst E₁₀) q ∙ t }) (nine-onto v) })
        (Ten.exact C.u (invisible C.u (C.killed C.C.generator))))

relation : fst A₉
relation = fst lift-class

abstract
  suspends : fst up relation ≡ S.∣ W₁₁.W.w ∘∙ ν 16 ∣₂
  suspends = snd lift-class ∙ cong (fst D₁₁.attaching) (third-stem-at-one 16)

  dies : isInKer rise relation
  dies = cong (fst (iterate 23 10 4)) (snd lift-class)
    ∙ cong (fst (iterate 24 11 3)) (C.killed C.C.generator)
    ∙ pres1 (snd (iterate 24 11 3))

  twice : pos 2 ℤ[ A₉ ]· relation ≡ X.1g
  twice = two relation dies

  unique : (x : fst A₉) → fst up x ≡ S.∣ W₁₁.W.w ∘∙ ν 16 ∣₂ → x ≡ relation
  unique x p = mono {x} {relation} (p ∙ sym suspends)

module Binary = Generated A₉ relation 1 twice

abstract
  exact : (x : fst A₉) → isInKer rise x ≡ isInIm Binary.hom x
  exact x = hPropExt (S.squash₂ _ _) T.squash₁
    (λ p → T.map (λ { (i , t) → pos (fst i) ℤ[ ℤGroup/ 2 ]· (1 , tt) ,
      homPresℤ· Binary.hom (1 , tt) (pos (fst i))
      ∙ cong (pos (fst i) ℤ[ A₉ ]·_) (X.·IdR relation)
      ∙ mono {pos (fst i) ℤ[ A₉ ]· relation} {x}
        (homPresℤ· up relation (pos (fst i)) ∙ cong (pos (fst i) ℤ[ A₁₁ ]·_) (snd lift-class) ∙ t) })
      (transport (C.kernel (fst up x)) (kernel x p)))
    (T.rec (S.squash₂ _ _) λ { (i , t) → cong (fst rise) (sym t)
      ∙ homPresℤ· rise relation (pos (fst i))
      ∙ cong (pos (fst i) ℤ[ Stable ]·_) dies ∙ rUnitℤ· Stable (pos (fst i)) })

-- Suspension from either S⁸ or S⁹ is an equivalence on all odd torsion.
module Odd (r : ℕ) where
  private
    p = suc (2 · r)
    a = π'-comm 19 {A = S₊∙ 8}
    b = π'-comm 20 {A = S₊∙ 9}
    c = π'-comm 26 {A = S₊∙ 15}
    module U = Transfer.At a c (iterate 20 7 7) p
    module V = Transfer.At b c rise p
    module X₈ = U.Kernel 4 (Transfer.compose {m = 2} {n = 2} (Transfer.two r) (Transfer.two r)) four
    module X₉ = V.Kernel 2 (Transfer.two r) two

  eight : GroupEquiv U.X.group U.Y.group
  eight = X₈.Cover.equivalence 2 (Transfer.two r) (λ y → onto (pos 2 ℤ[ Stable ]· y))

  nine : GroupEquiv V.X.group V.Y.group
  nine = X₉.Cover.equivalence 2 (Transfer.two r) (λ y → from-nine (pos 2 ℤ[ Stable ]· y))
