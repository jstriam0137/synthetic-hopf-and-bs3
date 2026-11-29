{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.Cellular.ChamberMarkSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin.Base using (Fin)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.OrientedSamples as OS
import SyntheticGeometry.Cellular.OrientedTopClass as OT
import SyntheticGeometry.Cellular.MarkedDual as MD
import SyntheticGeometry.Cellular.ClosedIncidence as Closed
import SyntheticGeometry.Cellular.MarkedCellClasses as MC
import SyntheticGeometry.Cellular.PrimitiveRestrictions as Primitive
import SyntheticGeometry.Cellular.DescendingTopClass as Descend
import SyntheticGeometry.Cellular.WaveAddition as Addition
import SyntheticGeometry.Cellular.MayerVietorisNull as MV

private
  variable ℓI ℓCell ℓQ ℓM : Level

module Family (ℓX ℓM : Level) (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (positive : (t : I) → F.Presentation.Triangle (presentation t) → Bool)
  (ori : (t : I) (x : F.Realization (presentation t)) → OS.Orientation (Q t x))
  (charts : OT.Family.Charts I presentation Q ori)
  (local : (t : I) (u v : F.Presentation.Triangle (presentation t))
    → PT.∥ MD.Family.Local.Walk I presentation positive t u v ∥₁)
  (closed : (t : I) → Closed.Closed (MD.side-at (presentation t)) (positive t)) where
  Total = Σ[ t ∈ I ] Σ[ x ∈ F.Realization (presentation t) ] Q t x
  module Model (M : I → Type ℓM) = MC.Family.Model ℓX I presentation Q positive ori charts M
    using (Mark; Domain; Regions; Base; P; Tangent; Orientations; pulled; root; finite-regions; read; module Top)
  module Class (M : I → Type ℓM) (X : Pointed ℓX) (m : Model.Mark M) =
    MC.Family.Model.Class ℓX I presentation Q positive ori charts M X m
      using (Weight; value; generates; detects; zero-class; module Collection)
  module Covering (M N : I → Type ℓM) (drop : (t : I) → N t → M t)
    (m : Model.Mark M) (n : Model.Mark N) (X : Pointed ℓX) =
    MC.Family.Covering ℓX I presentation Q positive ori charts M N drop m n X
      using (faces; projection; degree)
  Both : (I → Type ℓM) → (I → Type ℓM) → I → Type ℓM
  Both A D t = A t × D t

  module Square (A D U : I → Type ℓM) (unit-point : (t : I) → U t)
    (a : Model.Mark A) (d : Model.Mark D) (j : Model.Mark (Both A D)) (u : Model.Mark U) where
    BothMarks = Both A D
    from-total : Total → Model.Domain U
    from-total t = t , unit-point (fst t)
    left : Model.Domain BothMarks → Model.Domain A
    left (t , a , d) = t , a
    right : Model.Domain BothMarks → Model.Domain D
    right (t , a , d) = t , d
    face-left : Model.Regions BothMarks → Model.Regions A
    face-left ((t , av , dv) , f) = (t , av) , f
    face-right : Model.Regions BothMarks → Model.Regions D
    face-right ((t , av , dv) , f) = (t , dv) , f
    face-axis : Model.Regions A → Model.Regions U
    face-axis ((t , av) , f) = (t , unit-point t) , f
    face-diagonal : Model.Regions D → Model.Regions U
    face-diagonal ((t , dv) , f) = (t , unit-point t) , f

    module At (X : Pointed ℓX) where
      module CA = Class A X a
      module CD = Class D X d
      module CJ = Class BothMarks X j
      module CU = Class U X u
      module AJ = Covering A BothMarks (λ _ → fst) a j X
      module DJ = Covering D BothMarks (λ _ → snd) d j X
      module UA = Covering U A (λ t _ → unit-point t) u a X
      module UD = Covering U D (λ t _ → unit-point t) u d X
      Weight = CA.Weight
      total-class : Weight → Total → typ X
      total-class w t = CU.value w (from-total t)
      total-zero : total-class CU.Collection.zero-weight ≡ (λ _ → pt X)
      total-zero = funExt λ t → funExt⁻ CU.zero-class (from-total t)
      total-generates : isConnected 4 (typ X) → isConnected 3 (typ (Ω X))
        → (g : Total → typ X) → PT.∥ Σ[ w ∈ Weight ] g ≡ total-class w ∥₁
      total-generates cx cl g = PT.map
        (λ { (w , p) → w , funExt λ t → funExt⁻ p (from-total t) })
        (CU.generates local cx cl (λ x → g (fst x)))

    -- The same finite roots and dimensions are used at every target.
    module Counts
      (num4 : PT.∥ Fin 4 ≃ fiber face-left (Model.root a) ∥₁)
      (num3 : PT.∥ Fin 3 ≃ fiber face-right (Model.root d) ∥₁)
      (numA : PT.∥ Fin 3 ≃ fiber face-axis (Model.root u) ∥₁)
      (numD : PT.∥ Fin 4 ≃ fiber face-diagonal (Model.root u) ∥₁) where

      module Joint (X : Pointed ℓX) (cx : isConnected 4 (typ X)) (cl : isConnected 3 (typ (Ω X))) where
        module V = At X
        module Result = Primitive.Joint.Classes fst fst X V.total-class V.CA.value V.CD.value
          (V.total-generates cx cl) (V.CA.detects cl closed) (V.CD.detects cl closed)
          V.total-zero V.CA.zero-class V.CD.zero-class
          (V.UA.degree local 3 numA) (V.UD.degree local 4 numD) using (joint)
        open Result using (joint) public

      module Loop (Z : Pointed ℓX) (cx : isConnected 4 (typ (Ω Z)))
        (cl : isConnected 3 (typ (Ω (Ω Z)))) where
        module V = At (Ω Z)
        module Descent = Descend.Descent left right fst fst (λ _ → refl) Z
          using (module Matching; module Classes)
        module Result = Descent.Classes V.CJ.value V.CA.value V.CD.value V.total-class
          (V.CA.generates local cx cl) (V.CD.generates local cx cl) (V.CJ.detects cl closed)
          (V.AJ.degree local 4 num4) (V.DJ.degree local 3 num3)
          (V.UA.degree local 3 numA) (V.UD.degree local 4 numD) using (extend)
        open Result using (extend) public

        module Common = Model BothMarks
        module Wave = Addition.Flags Common.Base Common.P Common.Tangent
          (Common.Top.faces Common.pulled) Z (isFinSet→Discrete (Common.finite-regions j))
          (λ f → positive (fst (fst f)) (snd f)) (Common.root j)
          using (four-minus-three)
        difference : (k : Model.Domain BothMarks → typ (Ω Z))
          → PT.∥ Σ[ f ∈ (Model.Domain A → typ (Ω Z)) ] Σ[ g ∈ (Model.Domain D → typ (Ω Z)) ]
            ((x : Model.Domain BothMarks) → k x ≡ sym (f (left x)) ∙ g (right x)) ∥₁
        difference k = PT.rec PT.squash₁
          (λ { (w , h) → PT.rec PT.squash₁ (λ ha → PT.map (λ hd →
            (λ x → sym (V.CA.value w x)) , (λ y → sym (V.CD.value w y)) ,
            (λ x → funExt⁻ h x ∙ Wave.four-minus-three w (Common.read x)
              ∙ cong₂ _∙_ (sym (funExt⁻ ha x)) (cong sym (sym (funExt⁻ hd x)))))
            (V.DJ.degree local 3 num3 w)) (V.AJ.degree local 4 num4 w) })
          (V.CJ.generates local cx cl k)
