{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesFibreComparison where

-- The bottom letter of a James word lifts to the fibre of the
-- James–Hopf map. Its composite with the projection gives suspension.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□; botᵣ)
open import StemThree.FiniteFamilyBound using (isPropImageBound)
open import StemEightBound using (ImageTwo; stable; sixfold)
import JamesRimPrimaryLift as J
import JamesTest
import OddFibre
open import OddKernel using (A₂; E₂)
import StemSeven.RimRunJames as Pairs

-- A based nullhomotopy determines a based lift. The two sides of the
-- square at the basepoint agree via its diagonal.
module FibreLift {X A B : Pointed₀} (f : A →∙ B) (u : X →∙ A)
                 (q : f ∘∙ u ≡ const∙ X B) where
  private
    null : (x : typ X) → fst f (fst u x) ≡ pt B
    null x i = fst (q i) x

    based : null (pt X) ≡ cong (fst f) (snd u) ∙ snd f
    based = (λ k i → snd (q i) (k ∧ i)) ∙ (λ k i → snd (q (i ∧ ~ k)) i)

  lift : X →∙ π'LES.fib f
  fst lift x = fst u x , null x
  snd lift = cong (fst u (pt X) ,_) based
    ∙ (λ i → snd u i , compPath-filler' (cong (fst f) (snd u)) (snd f) (~ i))

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module C = OddFibre.Comparison h p

  unit = toSuspPointed (S₊∙ 2)

  abstract
    bottom-null : h ∘∙ unit ≡ const∙ (S₊∙ 2) (Ω (S₊∙ 5))
    bottom-null = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
      cong (fst h) (cong (λ f → fst f x) (sym J.bottom-unit))
      ∙ cong (λ f → fst f (P.inr x)) p ∙ snd (toSuspPointed (S₊∙ 4)))

  module L = FibreLift h unit bottom-null
  j = L.lift
  projection : C.F.fib →∙ Ω (S₊∙ 3)
  projection = fst , refl

  abstract
    on-loops : (f : S₊∙ 10 →∙ S₊∙ 2) → projection ∘∙ (j ∘∙ f) ≡ unit ∘∙ f
    on-loops f = →∙Homogeneous≡ (isHomogeneousPath _ _) refl

    triangle : (z : fst A₂) → fst C.project (fst (π'LES.A→B j 9) z) ≡ fst E₂ z
    triangle = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong S.∣_∣₂ (cong (botᵣ {A = S₊∙ 2} 10) (on-loops f)
        ∙ sym (bot□ {A = S₊∙ 2} 9 f))

  module Reduction = C.Bottom j triangle
  open Reduction public using (OddBoundary; exact; complete; boundary; module G)

-- One good extension suffices. No global selection of a James map is required.
Witness = Σ[ h ∈ JamesTest.James ] Σ[ p ∈ JamesTest.Agreement h ] On.OddBoundary h p

abstract
  reduce : T.∥ Witness ∥₁ → ImageTwo
  reduce = T.rec (isPropImageBound 2 (fst sixfold)) λ { (h , p , t) →
    On.C.Test.reduce h p (On.exact h p t) }

  uniform : ((h : JamesTest.James) (p : JamesTest.Agreement h) → On.OddBoundary h p) → ImageTwo
  uniform torsion = reduce (T.map (λ { (h , p) → h , p , torsion h p }) Pairs.extension)

complete = λ (w : T.∥ Witness ∥₁) → stable (reduce w)
