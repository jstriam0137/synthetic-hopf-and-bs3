{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NoHalf where

-- A parity character on the stable group is enough once it is known to
-- kill involutions and double suspensions. This argument uses no order
-- or size hypothesis on any homotopy group.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Data.Empty using (⊥)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Projection using (Projection; SphereFibre; G; D₇; module W)
open import StemSeven.Reduction using (module GG; NoHalf)
open import StemSeven.SuspensionZero using (first; first-invariant)
open import StemSeven.DetectorAPI using (Detector)
import StemSeven.Signs as Sign
import StemSeven.Reduction as R

private
  module M = GroupStr (snd (ℤGroup/ 2))
  module Twice = Sign.At.Abelian G (π'-comm 14 {A = S₊∙ 9})

module On (f : Projection) (s : SphereFibre f) where
  open R.On f s
  ConnectingOnto = isSurjective (compGroupHom first ∂)

  abstract
    section-first : (t : fst D₇) → fst S.section (fst ∂ (fst first t)) ≡ fst first t
    section-first t = S.section-unique (fst first t) (first-invariant t)

    section-image : ConnectingOnto → (d : fst D) → isInIm first (fst S.section d)
    section-image surj d = T.map (λ { (t , p) → t ,
      sym (section-first t) ∙ cong (fst S.section) p }) (surj d)

  module Test (surj : ConnectingOnto) (det : Detector f) where
    open Detector det

    abstract
      read-lift : (d : fst D) → fst read (fst lift d) ≡ fzero
      read-lift d = T.rec (M.is-set _ _)
        (λ { (t , p) → cong (λ a → fst read (fst W.E a)) (sym p)
          ∙ twice-suspended t }) (section-image surj d)

      -- If 2x = 2y with y lifted from the fibre, x−y is an involution
      -- on which the parity character would have to be both 0 and 1.
      impossible : (y : fst G) → fst read y ≡ fzero
        → pos 2 ℤ[ G ]· y ≡ pos 2 ℤ[ G ]· x → ⊥
      impossible y q p = snotz (cong fst (sym evaluation ∙ kills-involution difference killed))
        where
        difference : fst G
        difference = x GG.· GG.inv y
        killed : pos 2 ℤ[ G ]· difference ≡ GG.1g
        killed = IsGroupHom.pres· (snd Twice.twice) x (GG.inv y)
          ∙ cong (pos 2 ℤ[ G ]· x GG.·_) (IsGroupHom.presinv (snd Twice.twice) y ∙ cong GG.inv p)
          ∙ GG.·InvR (pos 2 ℤ[ G ]· x)
        evaluation : fst read difference ≡ fone
        evaluation = IsGroupHom.pres· (snd read) x (GG.inv y)
          ∙ cong₂ M._·_ at-hopf (IsGroupHom.presinv (snd read) y
            ∙ cong M.inv q ∙ GroupTheory.inv1g (ℤGroup/ 2))
          ∙ M.·IdR _

      result : NoHalf
      result half = impossible (fst lift (fst dc)) (read-lift (fst dc))
        (sym (homPresℤ· lift (fst dc) (pos 2)) ∙ cong (fst lift) (snd dc) ∙ lift-boundary)
        where
        dc : SD.Half (fst ∂ c)
        dc = DB.half boundary (half-down half)

  abstract
    conclude : ConnectingOnto → T.∥ Detector f ∥₁ → NoHalf
    conclude surj = T.rec (isProp¬ _) (Test.result surj)
