{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinBarFaceValue where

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
import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence as Fct


module At (B : Type₀) (b₀ : B) (m s : ℕ) (t : L.Label m (suc s))
  (i : F.Fin (suc (suc s))) where
  module A = L.At B b₀ using (Total; chart; module A)
  module Bar = A.A using (Loops; face)
  Pth : B → Type₀
  Pth b = b₀ ≡ b
  u : L.Label m s
  u = P.selected t i .fst
  at-label : (x : A.Total t) → Fct.Label (L.colors m (Pth (x .fst))) (suc s)
  at-label x = P.native (Pth (x .fst)) t (x .snd)
  coface : (x : A.Total t) → Fct.Label (L.colors m (Pth (x .fst))) s
  coface x = Fct.delete (L.colors m (Pth (x .fst))) s i (at-label x)
  selected : (x : A.Total t) → L.cell-label (Pth (x .fst)) u ≡ coface x .fst
  selected x = sym (cong fst (P.native-deletion (Pth (x .fst)) t i (x .snd)))
  value : (x : A.Total t) → L.Values (Pth (x .fst)) u
  value x = subst (parameter (L.colors m (Pth (x .fst))) s) (sym (selected x)) (coface x .snd)
  abstract
    comparison : (x : A.Total t) → A.chart u .fst (x .fst , value x) ≡ Bar.face (P.position i) (A.chart t .fst x)
    comparison (b , z) = cong (λ w → A.chart u .fst (b , w))
      (fromPathP (λ k → P.native-deletion (Pth b) t i z k .snd)) ∙ P.At.face-chart B b₀ t i (b , z)
