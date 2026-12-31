{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaEtaToda where

-- A representative of ⟨κη,η,ν⟩ at filtration five. Its nonzero
-- h₀g reading removes the corresponding boundary into stem 19.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
open import VanishingClient using (fourth)
open import StableTower
open import StableProfiles using (P4)
open import HopfWitnesses using (η₆₁)
open import NuStarNu using (ν₆₂; nu63)
import StableTimeline
import KappaEtaObstruction
import KappaNuStable
import FourteenDepth
import LiftRepresentatives
import EtaNuTopReading
import AdamsDoubleReadout as Read
import TodaPostcomposition
open ST using (∣_∣₂)

private
  module R = EtaNuTopReading.On η₆₁ ν₆₂ using (module Given; module M)
  module S = Cells.At 61 60 η₆₁
  abstract
    right : T.∥ R.M.Right ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (fourth 55) ∣ η₆₁ ∘∙ ν₆₂ ∣₂ (1π' 65))

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₅; o₄; module B₄; module C₄; X₅; o₅; module B₅; module D₅; module R₅′; h₁)
  module A = KappaEtaObstruction.Over t
  a₅ = ∣ o₅ (8 , tt) ∣₂
  Hit = Read.At.Hit 64 X₅ a₅
  private
    module L = C₄.Axis (8 , tt) using (kernel; r)
    module M = D₅.Single (8 , tt) tt

  module Given (s : A.A.Product) where
    open A.Given s using (g; module J; left; obstruction)
    module W = TodaPostcomposition.Along g (idfun∙ (S₊∙ 61)) g (∘∙-idˡ g) η₆₁ ν₆₂

    abstract
      vanishes : (l : J.Left) (r : J.Right) → fst L.r (J.value l r) ≡ 1π' 66
      vanishes l r = cong ∣_∣₂ (sym (∘∙-assoc (o₄ (8 , tt)) (J.extension l) (J.coextension r)))
        ∙ cong (fst (coHomHom∙ {G = ℤ/2} 66 (J.coextension r))) (S.vanishes 64 (λ p → <→≢ (2 , refl) (sym p))
          (λ p → <→≢ (4 , refl) (sym p)) ∣ o₄ (8 , tt) ∘∙ J.extension l ∣₂)
        ∙ IsGroupHom.pres1 (snd (coHomHom∙ {G = ℤ/2} 66 (J.coextension r)))

      witness : (l : J.Left) (r : J.Right) → Hit
      witness l r = T.rec T.squash₁ (λ { (v , z) → T.map
        (λ { ((w , a) , _) → w ,
          R.Given.reads o₄ g nu63 (o₅ (8 , tt)) (R₅′.incidence (snd t₅) (8 , tt)) l r w
            (a ∙ cong (J.extension l ∘∙_) (W.same r)) (obstruction l) })
        (LiftRepresentatives.Along.realize 65 B₄.S.projection
          (J.extension l ∘∙ J.coextension r) v z) }) (L.kernel tt (J.value l r) (vanishes l r))

      represent : Hit
      represent = T.rec2 T.squash₁ witness left right

  abstract
    hit : Hit
    hit = T.rec T.squash₁ Given.represent (A.A.lift-product (FourteenDepth.Over.hit t KappaNuStable.odd))

    mono : isInjective (B₅.proj 64)
    mono = T.rec (isPropIsInjective _) (λ { (v , nz) → D₅.injects 64 (M.onto ∣ v ∣₂ nz) }) hit
