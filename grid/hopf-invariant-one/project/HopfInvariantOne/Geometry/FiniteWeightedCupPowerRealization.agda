{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteWeightedCupPowerRealization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; ∸-≤; ≤-trans)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import HopfInvariantOne.Algebra.FiniteWeightRows as Weights
import HopfInvariantOne.Geometry.FiniteWeightedCupPowerEntries as Entries
import HopfInvariantOne.Geometry.FiniteWeightedCupPowerAxis as Axis
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as Tag
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon

module At (Y M : Type₀) (finite : isFinOrd M) (weight : M → ℕ) (rep : (m : M) → Y → EM ℤ/2 (weight m)) where
  module E = Entries.At Y M finite weight rep using (module P; module From)
  module Wg = Weights.At M finite weight using (module Step; Row)
  module P = E.P.P
  leaf : (m : M) → Mon.At.P.Class Y
  leaf m = weight m , ST.∣ rep m ∣₂
  value : (Z : Type₀) {s : ℕ} → V.Vec M s → (Z → P.Power s) → Mon.At.P.Class Z
  value Z V.[] f = Mon.At.P.one Z
  value Z (m V.∷ ms) f = Mon.At.raw Z (Tag.Tag.pull Z (λ z → f z F.zero) (leaf m)) (value Z ms (λ z i → f z (F.suc i)))
  module From (D : ℕ) (b : E.P.C.Basis D) where
    module W = E.From D b using (class)
    module Step (s t : ℕ) (le : t ≤ D) where
      module S = Axis.At.From.Step Y M finite weight rep D b s t le using (join)
      module L = Wg.Step s t using (drop; head-ok; module C)
      module J = L.C using (count; left; right; degree; mask; labels)
      left-bound : (i : F.Fin J.count) → J.left i ≤ D
      left-bound i = ≤-trans (∸-≤ t (J.right i)) le
      X = P.Power (suc s)
      Product = P.Power s × Y
      module Tx = Tag.Tag X
      module T = Tag.Tag Product
      tail : X → P.Power s
      tail f i = f (F.suc i)
      head : X → Y
      head f = f F.zero
      split = Iso.fun (P.power-step s)
      separate : (i : F.Fin J.count) (x : E.P.G s (J.left i) .fst) →
        (t , S.join i x) ≡ Mon.At.raw X (Tx.pull head (leaf (J.mask i))) (Tx.pull tail (J.left i , x))
      separate i x = cong (Tx.pull split) (sym shift) ∙ Tx.pull-raw split left right
        ∙ cong₂ (Mon.At.raw X) (Tx.composite split fst (p , x)) (Tx.composite split snd (leaf (J.mask i))) ∙ Mon.At.comm X _ _
        where
        p = J.left i
        q = J.right i
        left right : T.Class
        left = T.pull fst (p , x)
        right = T.pull snd (leaf (J.mask i))
        shift : Mon.At.raw Product left right ≡ (t , subst (λ z → coHom z ℤ/2 Product) (J.degree i) (Mon.At.raw Product left right .snd))
        shift = ΣPathP (J.degree i , subst-filler (λ z → coHom z ℤ/2 Product) (J.degree i) (Mon.At.raw Product left right .snd))
    represents : (s t : ℕ) (le : t ≤ D) (r : E.P.R.Row s t) (Z : Type₀) (f : Z → P.Power s) →
       Tag.Tag.pull Z f (t , W.class s t le r) ≡ value Z (r .fst) f
    represents zero zero le (V.[] , w) Z f = refl
    represents zero (suc t) le r Z f = Empty.rec (E.P.R.no-row t r)
    represents (suc s) t le (m V.∷ ms , e) Z f = cong (T.pull f) (S.separate i x)
      ∙ T.pull-raw f _ _ ∙ cong₂ (Mon.At.raw Z)
        (T.composite f S.head (leaf (S.J.mask i)) ∙ cong (λ v → T.pull (λ z → f z F.zero) (leaf v)) label)
        (T.composite f S.tail (S.J.left i , x) ∙ represents s (S.J.left i) (S.left-bound i) u Z (λ z j → f z (F.suc j)))
      where
      module T = Tag.Tag Z
      module S = Step s t le
      r : E.P.R.Row (suc s) t
      r = m V.∷ ms , e
      i = S.L.drop r .fst
      u = S.L.drop r .snd
      x = W.class s (S.J.left i) (S.left-bound i) u
      label : S.J.mask i ≡ m
      label = cong fst (secEq S.J.labels (m , S.L.head-ok m ms e))
