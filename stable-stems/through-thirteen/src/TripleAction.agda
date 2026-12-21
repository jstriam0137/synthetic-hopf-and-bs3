{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleAction where

-- An unordered product over RP². Instead of choosing a strict
-- multiplication with permutation coherences, lift the diagonal
-- through the wedge and then evaluate the leaves of the pinch.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω^→; Ω^→pres∙; Ω^→∘∙)
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import Cubical.Homotopy.Group.Base
import ProjectiveSkeleton as P
open import RelativePair using (Two; standard)
open import PairNorm using (U)
open import Pinch using (W; incl; module At)
open import TripleBottom using (g; module Universal)

Triple : Pointed₀ → Pointed₀
Triple X = Ω (Ω (Ω X))
module M = At g

module On (Y : Pointed₀) where
  A = S₊∙ 3
  maps : typ (Triple Y) → A →∙ Y
  maps = Cubical.Homotopy.Group.Base.Ω→SphereMap 3 {A = Y}
  fold : {I : Two} → (fst I → typ (Triple Y)) → W I →∙ Y
  fst (fold v) (inl tt) = pt Y
  fst (fold v) (inr (i , x)) = fst (maps (v i)) x
  fst (fold v) (push i t) = snd (maps (v i)) (~ t)
  snd (fold v) = refl

  product : (I : Two) → M.Pinch I → (fst I → typ (Triple Y)) → typ (Triple Y)
  product I z v = fst (Ω^→ 3 (fold {I} v)) (M.read {I} z)

  opaque
    axis : (I : Two) (v : fst I → typ (Triple Y)) (i : fst I) →
      fst (Ω^→ 3 (fold {I} v)) (fst (Ω^→ 3 (incl {I} i)) g) ≡ v i
    axis I v i = cong (λ h → fst h g)
      (sym (Ω^→∘∙ 3 (fold {I} v) (incl {I} i))
      ∙ cong (Ω^→ 3) (ΣPathP (refl , sym (rUnit (snd (maps (v i)))))))
      ∙ Universal.evaluate 2 (v i)

    ordered : (v : fst standard → typ (Triple Y)) →
      product standard M.ordered v ≡ v true ∙ v false
    ordered v = Ω^→pres∙ (fold {standard} v) 2 _ _
      ∙ cong₂ _∙_ (axis standard v true) (axis standard v false)

  Family = (p : P.RP 2) → (fst (U (fst p)) → typ (Triple Y)) → typ (Triple Y)
  Product = Σ[ μ ∈ Family ] ((v : fst standard → typ (Triple Y)) →
    μ (P.origin 2) v ≡ v true ∙ v false)

  abstract
    construct : T.∥ Product ∥₁
    construct = T.rec T.squash₁ (λ s → T.map
      (λ h → (λ p → product (U (fst p)) (s p)) ,
        λ v → cong (λ z → product standard z v) h ∙ ordered v)
      (Dim.inhabited (isConnectedPath 1 (isConnectedSubtr 2 1 (M.connected standard))
        (s (P.origin 2)) M.ordered)))
      (P.dimension 2 (λ p → M.Pinch (U (fst p))) (λ p → M.connected (U (fst p))))
