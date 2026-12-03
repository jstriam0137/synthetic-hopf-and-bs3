{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinPathIncidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to real; inr to extra)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (plus; parameter)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (pair; boundary)
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as P
import HopfInvariantOne.Geometry.ColoredJoinCochainIncidence as I
import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation as O
import HopfInvariantOne.Geometry.ColoredJoinTotalIncidence as H
import HopfInvariantOne.Geometry.ColoredJoinBarFaceValue as V
import HopfInvariantOne.Geometry.ColoredJoinFacetInput as Input
import HopfInvariantOne.Geometry.ColoredJoinCommonConnecting as Common

-- Computes the genuine cohomological cell component on the entire
-- family of path tuples, indexed by ordinary bar faces.
module At (B : Type₀) (b₀ : B) (m s d : ℕ) (t : L.Label m (suc s))
  (i : F.Fin (suc (suc s))) (G : AbGroup ℓ-zero) where
  module A = L.At B b₀ using (Total; chart; module A)
  module Bar = A.A using (Loops; face)
  Z = EM∙ G d
  module Face = V.At B b₀ m s t i using (u; at-label; selected; comparison)
  u : L.Label m s
  u = Face.u
  module Coefficient (ψ : Bar.Loops s → typ (Loops s Z)) where
    φ : (b : B) → L.Values (b₀ ≡ b) u → typ (Loops s Z)
    φ b z = ψ (A.chart u .fst (b , z))
    module X = H.At B (λ b → L.colors m (b₀ ≡ b)) s d (λ b → L.cell-label (b₀ ≡ b) u) G φ
      (A.Total t) fst Face.at-label using (actual; incident; module D; module R)

    module Hit = X.R.Hit i Face.selected using (pulled; eval)
    pull : (z : A.Total t) → Hit.pulled z ≡ ψ (Bar.face (P.position i) (A.chart t .fst z))
    pull z = cong ψ (Face.comparison z)

    intrinsic : plus (A.Total t × boundary (pair (suc s))) →∙ Z
    intrinsic = Input.entry (A.Total t) s Z (λ v → ψ (Bar.face (P.position i) (A.chart t .fst v))) i

    abstract
      same : Hit.eval ≡ intrinsic
      same = ΣPathP (funExt (λ { (real (v , a)) → cong (λ h → I.evaluate s i Z h (O.orientation s i .fst a)) (pull v) ;
                               (extra tt) → refl }) , refl)
      formula : X.actual ≡ X.D.L.connecting .fst ST.∣ intrinsic ∣₂
      formula = X.incident i Face.selected ∙ cong (λ f → X.D.L.connecting .fst ST.∣ f ∣₂) same

    module Shared = Common.At (A.Total t) s d G (λ v → ψ (Bar.face (P.position i) (A.chart t .fst v))) i
      using (value; computes)
    abstract
      geometric : X.actual ≡ Shared.value
      geometric = formula ∙ sym Shared.computes
