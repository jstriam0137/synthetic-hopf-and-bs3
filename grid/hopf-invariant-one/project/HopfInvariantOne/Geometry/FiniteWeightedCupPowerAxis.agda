{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteWeightedCupPowerAxis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as Fin
import Cubical.Data.Vec.Base as Vec
open import Cubical.Relation.Nullary using (yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomEquiv; 0ₕ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteWeightedCupPowers as Powers
import HopfInvariantOne.Geometry.FiniteExternalCupTensor as Tensor

module At (Y M : Type₀) (finite : isFinOrd M) (weight : M → ℕ) (rep : (m : M) → Y → EM ℤ/2 (weight m)) where
  module P = Powers.At Y M finite weight rep using (module C; module R; module P; module From; G; V)
  module From (D : ℕ) (b : P.C.Basis D) where
    module W = P.From D b using (module Step; chart)
    module Step (s t : ℕ) (le : t ≤ D) where
      module S = W.Step s t le using (module J; module L; module Col; module E; left-bound)
      module J = S.J using (count; left; right; degree; mask)
      module L = S.L using (drop; split; Tail)
      module T = Tensor.At Y ℤ/2Ring t J.count J.left J.right J.degree (λ i → rep (J.mask i)) (P.P.Power s) using (H; tensor; module Coordinates)
      module E = T.Coordinates S.E.verified using (projection; selected; missing)
      shift : AbGroupEquiv (coHomGr t ℤ/2 (Cubical.Data.Sigma._×_ (P.P.Power s) Y)) (P.G (suc s) t)
      shift = coHomEquiv {G = ℤ/2} t (P.P.power-step s)
      previous : (i : F.Fin J.count) → AbGroupEquiv (P.G s (J.left i)) (P.V s (J.left i))
      previous i = W.chart s (J.left i) (S.left-bound i)
      join : (i : F.Fin J.count) → P.G s (J.left i) .fst → P.G (suc s) t .fst
      join i x = shift .fst .fst (subst T.H (J.degree i) (T.tensor (J.left i) (J.right i) x ST.∣ rep (J.mask i) ∣₂))
      read : (u : P.R.Row (suc s) t) → P.G (suc s) t .fst → ℤ/2 .fst
      read u x = W.chart (suc s) t le .fst .fst x u
      local : (u : P.R.Row (suc s) t) (x : T.H t) →
        read u (shift .fst .fst x) ≡ previous (L.drop u .fst) .fst .fst (E.projection (L.drop u .fst) .fst x) (L.drop u .snd)
      local u x = cong (λ a → previous (L.drop u .fst) .fst .fst (E.projection (L.drop u .fst) .fst a) (L.drop u .snd)) (retEq (shift .fst) x)
      hit : (u : P.R.Row (suc s) t) (x : P.G s (J.left (L.drop u .fst)) .fst) →
        read u (join (L.drop u .fst) x) ≡ previous (L.drop u .fst) .fst .fst x (L.drop u .snd)
      hit u x = local u _ ∙ cong (λ a → previous i .fst .fst a (L.drop u .snd)) (E.selected i (J.degree i) x)
        where i = L.drop u .fst
      miss : (u : P.R.Row (suc s) t) (i : F.Fin J.count) → ¬ (i ≡ L.drop u .fst) → (x : P.G s (J.left i) .fst) →
        read u (join i x) ≡ fzero
      miss u i ne x = local u _ ∙ cong (λ a → previous j .fst .fst a (L.drop u .snd)) (E.missing i j ne (J.degree i) x)
        ∙ funExt⁻ (IsGroupHom.pres1 (previous j .snd)) (L.drop u .snd)
        where j = L.drop u .fst
