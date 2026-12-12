{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module RightHopfProjectiveCofiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
open import Hopf.Spheres.Index using (quaternionic⁺)
import Hopf.Spheres.PositiveHopf as Positive
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import SyntheticGeometry.BS3.ClutchingLine as Line
import SyntheticGeometry.PathProjective as HP

open import Cubical.Homotopy.Loopspace using (Ω)

module WithCoordinate {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B)
  (product : (x y : S₊ 3) → e .fst .fst (Stage.sphere3-multiply x y) ≡ e .fst .fst x ∙ e .fst .fst y) where
  module U = Positive.Construction quaternionic⁺ (ptSn 3) Stage.sphere3-multiply
    (subst isEquiv (sym (funExt Stage.sphere3-unit-left)) (idIsEquiv _))
    (subst isEquiv (sym (funExt Stage.sphere3-unit-right)) (idIsEquiv _))
  module T = U.F.H
  module Q = HP.Projective (typ B) (pt B)

  -- Right translation along the actual meridian becomes concatenation on the right.
  -- The line chart is chosen with inverse loop coordinate because the published
  -- first-stage line classifier reads a meridian in reverse.
  private
    coord = e .fst .fst
    inverse-loop = isoToEquiv (iso (sym {x = (pt B)} {y = (pt B)}) sym (λ _ → refl) (λ _ → refl))
    neg-coordinate = compEquiv∙ e (inverse-loop , refl)
    module L = Line.Construction (S₊∙ 3) B neg-coordinate

    normalized-agrees : (x a : S₊ 3) → U.multiply x a ≡ Stage.sphere3-multiply x a
    normalized-agrees x a = undo U.N.L Stage.sphere3-unit-left _
      ∙ cong (λ z → Stage.sphere3-multiply z a)
        (undo U.N.R Stage.sphere3-unit-right _ ∙ Stage.sphere3-unit-left x)
      where
      undo : (e : S₊ 3 ≃ S₊ 3) → ((z : S₊ 3) → e .fst z ≡ z)
        → (z : S₊ 3) → invEq e z ≡ z
      undo e h z = sym (h (invEq e z)) ∙ secEq e z

    read : (z : S.Susp (S₊ 3)) → T.family z → (pt B) ≡ L.classifier z
    read S.north = coord
    read S.south = coord
    read (S.merid a i) = ua→ {e = T.μ-eq a}
      {B = λ i → (pt B) ≡ coord a i} {f₀ = coord} {f₁ = coord}
      (λ x → transport⁻ (PathP≡compPath (coord x) (coord a) (coord (U.multiply x a)))
        (sym (cong coord (normalized-agrees x a) ∙ product x a))) i

    read-equiv : (z : S.Susp (S₊ 3)) → isEquiv (read z)
    read-equiv S.north = e .fst .snd
    read-equiv S.south = e .fst .snd
    read-equiv (S.merid a i) = isProp→PathP (λ i → isPropIsEquiv (read (S.merid a i)))
      (read-equiv S.north) (read-equiv S.south) i

  line : S₊ 4 ≃ Q.HP 1
  line = compEquiv (invEquiv U.F.baseEquiv) L.line

  line-fiber : (b : S₊ 4) → U.family b ≃ Q.principal 1 (line .fst b)
  line-fiber b = compEquiv (read z , read-equiv z)
    (substEquiv (λ w → (pt B) ≡ w) (sym (L.over z)))
    where z = invEq U.F.baseEquiv b

  total : S₊ 7 ≃ Q.Total 1
  total = compEquiv (invEquiv U.totalEquiv) (Σ-cong-equiv line line-fiber)

  over : (s : S₊ 7) → line .fst (U.projection s) ≡ Q.projection 1 (total .fst s)
  over s = refl

  cofiber-to-plane : P.cofib U.projection ≃ Q.HP 2
  cofiber-to-plane = compEquiv
    (P.pushoutEquiv (λ _ → tt) U.projection (λ _ → tt) (Q.projection 1)
      total (idEquiv Unit) line refl (funExt over))
    (compEquiv (P.symPushout (λ _ → tt) (Q.projection 1)) (invEquiv (Q.Successor.successor 1)))

  on-line : (b : S₊ 4)
    → cofiber-to-plane .fst (P.inr b) ≡ Q.inclusion 1 (line .fst b)
  on-line b = retEq (Q.Successor.successor 1) (Q.inclusion 1 (line .fst b))
