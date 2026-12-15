{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesTest where

-- A sufficient condition for the sixfold suspension image to have
-- at most two elements. Only the kernel implication is left as input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; hom-botᵣ⁻'; hom-botᵣ)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound)
import StemThree.GroupImageBound as Image
import JamesRimPrimaryLift as J
import StemSeven.RimRunJames as Pairs
open import UnstableClient using (eleven-five)
open import SuspensionImage using (module Descent)
open Descent using (sixfold)
open Descent.D using (A₃)

James = Ω (S₊∙ 3) →∙ Ω (S₊∙ 5)

Agreement : James → Type₀
Agreement h = h ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 4) ∘∙ J.collapse

ImageTwo = ImageBound 2 (fst sixfold)

private
  target = π'Gr 10 (S₊∙ 5)

  to-loops : GroupHom A₃ (π'Gr 9 (Ω (S₊∙ 3)))
  fst to-loops = ST.map (Iso.inv (botᵣIso {A = S₊∙ 2} 10))
  snd to-loops = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    (λ f g → cong ST.∣_∣₂ (hom-botᵣ⁻' {A = S₊∙ 2} 9 f g)))

  from-loops : GroupHom (π'Gr 9 (Ω (S₊∙ 5))) target
  fst from-loops = ST.map (Iso.fun (botᵣIso {A = S₊∙ 4} 10))
  snd from-loops = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    (λ f g → cong ST.∣_∣₂ (hom-botᵣ {A = S₊∙ 4} 9 f g)))

module On (h : James) (agreement : Agreement h) where
  H : GroupHom A₃ target
  H = compGroupHom to-loops (compGroupHom (π'∘∙Hom 9 h) from-loops)

  Kernel = (x : fst A₃) → isInKer H x → isInKer sixfold x

  -- The π₁₁(S⁵) coordinate needs two labels. Inside its kernel
  -- stabilization has one label under the proposed implication.
  abstract
    two : ImageBound 2 (fst H)
    two n f = PT.∣ label , (λ i j p → sym (secEq e (fst H (f i)))
      ∙ cong (fst e) p ∙ secEq e (fst H (f j))) ∣₁
      where
      e : Fin 2 ≃ fst target
      e = fst eleven-five
      label : Fin n → Fin 2
      label i = invEq e (fst H (f i))

    bound : Kernel → ImageTwo
    bound kernel = Image.extension sixfold H {m = 2} {n = 1} two
      (λ _ f → PT.∣ (λ _ → fzero) , (λ i j _ →
        kernel (fst (f i)) (snd (f i)) ∙ sym (kernel (fst (f j)) (snd (f j)))) ∣₁)

Test = (h : James) (agreement : Agreement h) → On.Kernel h agreement

-- The ordered-pair construction provides such an extension merely.
-- Elimination into the family bound requires no choice of extension.
abstract
  sufficient : Test → ImageTwo
  sufficient test = PT.rec (isPropImageBound 2 (fst sixfold))
    (λ { (h , p) → On.bound h p (test h p) }) Pairs.extension
