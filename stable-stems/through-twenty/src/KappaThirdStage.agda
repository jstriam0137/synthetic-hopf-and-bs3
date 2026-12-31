{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaThirdStage where

-- A filtration-three lift of κ. Lift the outgoing map twice, by
-- the gaps in the cone, and use the even top projection once.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
open import StableTower
open import StableProfiles using (P0; P1)
open import FreeSteenrodLayer using (module Layer)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
open import KappaTowerFactor using (κ; Factor; factors)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import StableProfiles using (P2)
open import EighthClassification using (Klein)
open import KappaNuSphere using (X; module F; square)
open import HopfWitnesses using (σ₄₆; σ₅₃; sigma46; sigma53)
open import StableAugmentation using (module Origin)
import StableHopfReadings
import BinaryCoordinate
open IsGroupHom
open import KappaNuStable using (odd)
import StableTimeline
import FourteenDoubles
import FourteenDepth
open ST using (∣_∣₂)

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (X₀; o₀; module B₀; module D₀; X₁; o₁; module B₁; X₂; o₂; module B₂; module D₂; X₃; h₁)
  open FourteenDoubles.Over t using (module L₂; invisible₂)
  open FourteenDepth.Over t odd using (f₂; f₃)

  private
    module On (z : Factor κ) where
      open Factor z
      module L = Coordinates {L = Layer.coordinates P0 45} o₀ u
      module N (v : D →∙ X₁) = Coordinates {L = Layer.coordinates P1 44} o₁ v

      low : L.CoordinateZero
      low (0 , tt) = gap₀ ∣ o₀ (0 , tt) ∘∙ u ∣₂

      middle : (v : D →∙ X₁) → N.CoordinateZero v
      middle v (0 , tt) = gap₀ ∣ o₁ (0 , tt) ∘∙ v ∣₂
      middle v (1 , tt) = gap₁ ∣ o₁ (1 , tt) ∘∙ v ∣₂
      middle v (2 , tt) = gap₂ ∣ o₁ (2 , tt) ∘∙ v ∣₂
      middle v (3 , tt) = gap₃ ∣ o₁ (3 , tt) ∘∙ v ∣₂
      middle v (4 , tt) = gap₄ ∣ o₁ (4 , tt) ∘∙ v ∣₂
      middle v (5 , tt) = gap₅ ∣ o₁ (5 , tt) ∘∙ v ∣₂

      abstract
        step : (v : D →∙ X₁) → B₀.S.projection ∘∙ v ≡ u →
          (w : D →∙ X₂) → B₁.S.projection ∘∙ w ≡ v → isInIm f₃ κ
        step v p w q = T.map (λ { (x , e) → x , cong (fst f₂) e ∙ triangle })
          (L₂.kernel tt ∣ w ∘∙ a ∣₂ vanishes)
          where
          triangle : fst f₂ ∣ w ∘∙ a ∣₂ ≡ κ
          triangle = cong ∣_∣₂ (cong (B₀.S.projection ∘∙_)
            (sym (∘∙-assoc B₁.S.projection w a) ∙ cong (_∘∙ a) q)
            ∙ sym (∘∙-assoc B₀.S.projection v a) ∙ cong (_∘∙ a) p) ∙ value

          vanishes : isInKer L₂.r ∣ w ∘∙ a ∣₂
          vanishes = cong ∣_∣₂ (sym (∘∙-assoc (o₂ (6 , tt)) w a)) ∙ null ∣ o₂ (6 , tt) ∘∙ w ∣₂

        deep : isInIm f₃ κ
        deep = T.rec T.squash₁ (λ { (v , p) → T.rec T.squash₁
          (λ { (w , q) → step v p w q }) (N.merely-lift v (middle v)) }) (L.merely-lift low)

  abstract
    image : isInIm f₃ κ
    image = T.rec T.squash₁ On.deep factors

  private
    module A = StableHopfReadings.Over.FirstSigma t σ₄₆
    module B = StableHopfReadings.Over.SecondSigma t σ₅₃ using (lifts)
    module N = BinaryCoordinate.On 59 P2 43 X₂ o₂ (o₂ (6 , tt)) (D₂.null (6 , tt)) using (next)
    module W = GroupStr (snd (π'Gr 59 X₃))
    module Z = GroupStr (snd (π'Gr 59 X₂))
    module V = GroupStr (snd X)
    module D = GroupStr (snd (π'Gr 59 (EM∙ ℤ/2 60)))

    abstract
      initial : A.A.Reads (idfun∙ X₀) ∣ o₀ (0 , tt) ∣₂
      initial e = Origin.S.nonzero (sym (cong ∣_∣₂ (∘∙-idˡ Origin.S.gen)) ∙ e)

      appears : T.∥ Σ[ v ∈ π' 60 X₂ ] (¬ isInKer L₂.r v) × (fst f₂ v ≡ F.square-at) ∥₁
      appears = T.rec T.squash₁ (λ { (v , nz , e) → T.map
        (λ { (w , hit , p) → ∣ w ∣₂ , hit , cong ∣_∣₂
          (cong (B₀.S.projection ∘∙_) p ∙ sym (∘∙-assoc B₀.S.projection v σ₅₃)
            ∙ cong (_∘∙ σ₅₃) (e ∙ ∘∙-idʳ σ₄₆)) ∙ sym square })
        (B.lifts sigma53 v nz) }) (A.lifts sigma46 (idfun∙ X₀) initial)

      descend : (v : π' 60 X₂) (w : π' 60 X₃) → fst f₂ v ≡ fst f₃ w → isInKer L₂.r v
      descend v w e = sym (D.·IdR (fst L₂.r v))
        ∙ cong (fst L₂.r v D.·_) (sym (presinv (snd L₂.r) u ∙ cong D.inv (N.next w)
          ∙ GroupTheory.inv1g (π'Gr 59 (EM∙ ℤ/2 60))))
        ∙ sym (pres· (snd L₂.r) v (Z.inv u))
        ∙ invisible₂ _ (D₀.vacant 59 tt _ (pres· (snd f₂) v (Z.inv u)
          ∙ cong₂ V._·_ e (presinv (snd f₂) u) ∙ V.·InvR _))
        where
        u : π' 60 X₂
        u = fst (B₂.proj 59) w

  abstract
    outside : ¬ isInIm f₃ F.square-at
    outside m = T.rec2 Empty.isProp⊥ (λ { (w , q) (v , nz , p) →
      nz (descend v w (p ∙ sym q)) }) m appears

    identify : (y : fst X) → isInIm f₃ y → ¬ (y ≡ V.1g) → y ≡ κ
    identify y m nz = sym e ∙ cases (invEq (fst F.equivalence) y)
      (subst (isInIm f₃) (sym e) m) (λ z → nz (sym e ∙ z))
      where
      send : fst Klein → fst X
      send = fst (fst F.equivalence)
      e : send (invEq (fst F.equivalence) y) ≡ y
      e = secEq (fst F.equivalence) y

      cases : (i : fst Klein) → isInIm f₃ (send i) → ¬ (send i ≡ V.1g) → send i ≡ κ
      cases ((0 , tt) , (0 , tt)) _ h = Empty.rec (h (pres1 (snd F.equivalence)))
      cases ((0 , tt) , (1 , tt)) _ _ = F.second
      cases ((1 , tt) , (0 , tt)) r _ = Empty.rec (outside (subst (isInIm f₃) F.first r))
      cases ((1 , tt) , (1 , tt)) r _ = Empty.rec (outside (T.map2
        (λ { (v , p) (w , q) → v W.· w , pres· (snd f₃) v w
          ∙ cong₂ V._·_ p (q ∙ sym F.second)
          ∙ sym (pres· (snd F.equivalence) ((1 , tt) , (1 , tt)) ((0 , tt) , (1 , tt))) ∙ F.first })
        r image))
