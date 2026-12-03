{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinTotalCochainRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum.Base using () renaming (inl to real)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (into; pair; attachment; attach; square; boundary)
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as Labels
import HopfInvariantOne.Geometry.ColoredJoinTotalLayers as Layers
import HopfInvariantOne.Geometry.ColoredJoinLayerSummands as S
import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients as Radial
import HopfInvariantOne.Geometry.ColoredJoinTotalCochain as T
import HopfInvariantOne.Geometry.ColoredJoinCochainPackets as P
import HopfInvariantOne.Geometry.CofiberCounit as C

module At (B : Type₀) (b₀ : B) (m s d : ℕ) (u : L.Label m s) (G : AbGroup ℓ-zero)
  (ψ : L.At.Total B b₀ u → typ (Loops s (EM∙ G d))) where
  module X = Layers.At B b₀ m s using (P; ps; Parameters; normalized; Layer)
  Z = EM∙ G d
  native = λ (b : B) → L.cell-label (X.P b) u
  φ : (b : B) → L.Values (X.P b) u → typ (Loops s Z)
  φ b z = ψ (b , z)
  module Q = T.At B X.ps s native Z φ using (total; arrow)
  module Fiber (b : B) = P.At (X.ps b) s (native b) Z (φ b)
  f = into (pair s)
  module Family (v : L.Label m s) = Radial.At.Parameter s Z (X.Parameters v)
  module W = S.Split (L.Label m s) (λ v → Family.e v)
  inclusion : (v : L.Label m s) → cofib∙ (Family.e v) →∙ X.Layer
  inclusion v = ≃∙map X.normalized ∘∙ W.local v

  private
    module Read (v : L.Label m s) where
      e = Family.e v
      packet : X.Parameters v → C.ConeData f Z
      packet (b , z) = Fiber.record-at b (L.cell-label (X.P b) v) z
      combine : (X.Parameters v → C.ConeData f Z) → cofib∙ e →∙ Z
      combine p = C.cofiber-extension∙ e (pt Z) (λ x → p (x .fst) .fst (x .snd))
                                                (λ x → p (x .fst) .snd (x .snd))
      abstract
        computes : Q.total ∘∙ inclusion v ≡ combine packet
        computes = →∙Homogeneous≡ (isHomogeneousEM d) (funExt β)
          where
          β : (z : typ (cofib∙ e)) → Q.total .fst (inclusion v .fst z) ≡ combine packet .fst z
          β (inl tt) = refl
          β (inr ((b , y) , z)) = refl
          β (push ((b , y) , k) j) i = cong-∙ (Q.total .fst) first second i j
            where
            previous : typ (cofib∙ (Q.arrow .fst))
            previous = inr (Q.arrow .fst (real (b , attach (attachment (X.ps b) s (L.cell-label (X.P b) v , y)) k)))
            first : inl tt ≡ previous
            first = push (real (b , attach (attachment (X.ps b) s (L.cell-label (X.P b) v , y)) k))
            second : previous ≡ inclusion v .fst (inr ((b , y) , f k))
            second l = inr (real (b , square (attachment (X.ps b) s (L.cell-label (X.P b) v , y)) k (~ l)))

  abstract
    diagonal : Q.total ∘∙ inclusion u ≡ Family.encode u ψ
    diagonal = Read.computes u ∙ cong (Read.combine u) (funExt λ { (b , z) → Fiber.diagonal b z })

    off-diagonal : (v : L.Label m s) → (u ≡ v → ⊥) → Q.total ∘∙ inclusion v ≡ const∙ _ Z
    off-diagonal v neq = Read.computes v ∙ cong (Read.combine v) (funExt λ { (b , z) →
      Fiber.off-diagonal b (L.cell-label (X.P b) v) z (λ p → neq (isoFunInjective (Labels.labels m s (X.P b)) u v p)) })
      ∙ →∙Homogeneous≡ (isHomogeneousEM d) (funExt λ where
         (inl tt) → refl
         (inr _) → refl
         (push _ i) → refl)
