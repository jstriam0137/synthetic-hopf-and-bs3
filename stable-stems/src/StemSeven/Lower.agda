{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Lower where

-- A lower-dimensional route that never asks for an octonionic generator.
-- L is the image of the double suspension π₁₂(S⁵) → π₁₄(S⁷).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound
open import StemSeven.Projection using (Projection; SphereFibre; G; D₇)
open import StemSeven.Reduction using (module GG)
open import StemSeven.Main using (Stem; FibreCalculation)
import StemSeven.Main as Main
import StemSeven.Reduction as R
import StemSeven.Parity as P
import StemSeven.Signs as Signs
import StemSeven.JamesDescent as J
import StemSeven.Order120 as O
import StemSeven.Cyclic240 as Cy
import StemSeven.Divisibility as Div

Source = π'Gr 11 (S₊∙ 5)
L = imGroup J.double
module D = GroupStr (snd D₇)
module LL = GroupStr (snd L)
private
  module Twice = Signs.At.Abelian D₇ (π'-comm 12 {A = S₊∙ 7})
  four-power = compGroupHom Twice.twice Twice.twice

four : GroupHom Source G
four = compGroupHom J.double P.double
Upper = ImageBound 30 (fst J.double)
Exponent = (d : fst Source) → pos 30 ℤ[ D₇ ]· fst J.double d ≡ D.1g

incl : GroupHom L D₇
incl = fst , makeIsGroupHom (λ _ _ → refl)

abstract
  image-bound : Upper → Bound 30 (fst L)
  image-bound upper n u = T.map
    (λ { (label , test) → label , λ i j eq → Σ≡Prop (isPropIsInIm J.double) (test i j eq) })
    (image-via (fst incl) (fst J.double) snd upper n u)

  period : Exponent → (d : fst D₇) → pos 120 ℤ[ D₇ ]· d ≡ D.1g
  period exp d = T.rec (D.is-set _ _)
    (λ { (u , e) → multiply D₇ d 30 4 ∙ cong (pos 30 ℤ[ D₇ ]·_) (sym e) ∙ exp u })
    (J.descend d)

  scale-four : (y : fst D₇) → fst four-power y ≡ pos 4 ℤ[ D₇ ]· y
  scale-four y = sym (multiply D₇ y 2 2)

  -- A fourth root of 15z gives one of z by taking 4z − u.
  root : (z u : fst D₇) → pos 4 ℤ[ D₇ ]· u ≡ pos 15 ℤ[ D₇ ]· z
    → pos 4 ℤ[ D₇ ]· ((pos 4 ℤ[ D₇ ]· z) D.· D.inv u) ≡ z
  root z u p = sym (scale-four _) ∙ IsGroupHom.pres· (snd four-power) _ _
    ∙ cong₂ D._·_ (scale-four _ ∙ sym (multiply D₇ z 4 4))
      (IsGroupHom.presinv (snd four-power) u ∙ cong D.inv (scale-four u ∙ p))
    ∙ sym (D.·Assoc z (pos 15 ℤ[ D₇ ]· z) (D.inv (pos 15 ℤ[ D₇ ]· z)))
    ∙ cong (z D.·_) (D.·InvR _) ∙ D.·IdR z

module Thirty (bd : Upper) (y : fst Source) where
  z = fst J.double y
  point : fst L
  point = z , T.∣ y , refl ∣₁
  -- Finite exclusion 1,...,29 in the image forces the exact period.
  Apart = Div.On.Apart D₇ z 29

  module Small (apart : Apart) where
    private
      distinct : {i j : Fin 30} → pos (fst i) ℤ[ L ]· point ≡ pos (fst j) ℤ[ L ]· point → i ≡ j
      distinct {i} {j} p = toℕ-injective {k = 30}
        (Div.On.distinct D₇ z 29 apart i j
          (sym (homPresℤ· incl point (pos (fst i))) ∙ cong fst p
            ∙ homPresℤ· incl point (pos (fst j))))
      module F = Cy.Distinct.From L point 29 (image-bound bd) distinct
    image : GroupEquiv (ℤGroup/ 30) L
    image = F.equivalence
    killed : pos 30 ℤ[ D₇ ]· z ≡ D.1g
    killed = sym (homPresℤ· incl point (pos 30)) ∙ cong fst F.period

  module AtRoot (period-z : pos 30 ℤ[ D₇ ]· z ≡ D.1g)
    (two : ¬ pos 15 ℤ[ D₇ ]· z ≡ D.1g)
    (three : ¬ pos 10 ℤ[ D₇ ]· z ≡ D.1g)
    (five : ¬ pos 6 ℤ[ D₇ ]· z ≡ D.1g)
    (u : fst D₇) (lift-two : pos 4 ℤ[ D₇ ]· u ≡ pos 15 ℤ[ D₇ ]· z) where
    t = (pos 4 ℤ[ D₇ ]· z) D.· D.inv u
    private
      read : (n : ℕ) → pos (n · 4) ℤ[ D₇ ]· t ≡ pos n ℤ[ D₇ ]· z
      read n = multiply D₇ t n 4 ∙ cong (pos n ℤ[ D₇ ]·_) (root z u lift-two)
      module Gen = O.Generated D₇ t (read 30 ∙ period-z)
        (λ p → two (sym (read 15) ∙ p)) (λ p → three (sym (read 10) ∙ p))
        (λ p → five (sym (read 6) ∙ p))

    fibre : FibreCalculation
    fibre = Gen.equivalence (J.bound bd)
    at-one : fst (fst fibre) (1 , tt) ≡ t
    at-one = Gen.at-one (J.bound bd)
    stem : (f : Projection) → SphereFibre f → Stem
    stem f s = Main.On.from-fibre f s fibre

  from-short : Apart → (u : fst D₇) → pos 4 ℤ[ D₇ ]· u ≡ pos 15 ℤ[ D₇ ]· z
    → FibreCalculation
  from-short a = AtRoot.fibre (Small.killed a) (a (14 , tt)) (a (9 , tt)) (a (5 , tt))

module On (f : Projection) (s : SphereFibre f) where
  private
    module H = R.On f s
    module M = P.On f s
  abstract
    -- The inclusion of the image of E² into the stem is injective.
    reflect-bound : ImageBound 30 (fst four) → Upper
    reflect-bound bound n u = T.map
      (λ { (labels , read) → labels , λ i j e →
        isInjective→isMono P.double M.mono (read i j e) }) (bound n u)

    bound : Upper → Bound 240 (fst G)
    bound = H.bound-from-five

    eight : (g : fst G) → isInIm four (pos 8 ℤ[ G ]· g)
    eight g = T.rec T.squash₁ (λ { (d , e) → T.map (λ { (u , q) → u ,
      cong (fst P.double) q ∙ homPresℤ· P.double d (pos 4)
      ∙ cong (pos 4 ℤ[ G ]·_) e ∙ sym (multiply G g 4 2) }) (J.descend d) }) (M.doubles g)

    stable-period : Exponent → (g : fst G) → pos 240 ℤ[ G ]· g ≡ GG.1g
    stable-period exp g = T.rec (GG.is-set _ _)
      (λ { (u , e) → multiply G g 30 8 ∙ cong (pos 30 ℤ[ G ]·_) (sym e)
        ∙ sym (homPresℤ· P.double (fst J.double u) (pos 30))
        ∙ cong (fst P.double) (exp u) ∙ IsGroupHom.pres1 (snd P.double) }) (eight g)
