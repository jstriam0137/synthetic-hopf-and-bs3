{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveMaskInput where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec.Base as V
import Cubical.Data.Vec.Properties as VP
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable as Weight
import HopfInvariantOne.Geometry.EMAdmissibleCobarWeights as Weights
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Chart
import HopfInvariantOne.Geometry.ProjectiveBlockExpansion as Expansion
import HopfInvariantOne.Geometry.EMSquarefreeCoproduct as Cup
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon

module Lookup (X : Type₀) where
  module S = Cup.On X using (family)
  leaf : ∀ {l} (ks : V.Vec ℕ l) → S.family ks → F.Fin l → Mon.At.P.Class X
  leaf (d V.∷ ks) v F.zero = d , v .fst
  leaf (d V.∷ ks) v (F.suc i) = leaf ks (v .snd) i

module At (k D : ℕ) where
  module H = Weights.At k D using (module Fd; module H; module C; module W; module M; letter; letters; weights; classes)
  module P = Chart.At k D using (module C; value)
  module T = Expansion.Product H.W.X using (tagged; native)
  module L = Lookup H.W.X using (leaf)
  ks = H.C.degrees H.letters
  values = H.C.classes H.letters
  primitives = H.C.primitives H.letters
  private
    Data : V.Vec ℕ H.Fd.count → Type₀
    Data v = Σ (H.C.S.family v) (H.M.M.primitive-family v)
    lookup-letters : ∀ {l} (ls : V.Vec H.C.Letter l) (i : F.Fin l) →
      L.leaf (H.C.degrees ls) (H.C.classes ls) i ≡ H.C.value (V.lookup i ls)
    lookup-letters (z V.∷ ls) F.zero = refl
    lookup-letters (z V.∷ ls) (F.suc i) = lookup-letters ls i
  letter : (i : F.Fin H.Fd.count) → L.leaf ks values i ≡ H.C.value (H.letter i)
  letter i = lookup-letters H.letters i ∙ cong H.C.value (funExt⁻ (VP.FinVec→Vec→FinVec H.letter) i)
  mask : (t : ℕ) (a : P.C.Slice t) → (t , P.value t a) ≡ T.tagged ks values (a .fst)
  mask t (m , e) = sym (λ j → e j , subst-filler (λ d → coHom d ℤ/2 H.W.X) e (H.C.S.product H.H.weights H.classes m) j)
    ∙ sym (λ j → Weight.weight (H.weights j) m , H.C.S.product (H.weights j)
      (subst-filler Data H.weights (values , primitives) j .fst) m)
    ∙ T.native ks values m
